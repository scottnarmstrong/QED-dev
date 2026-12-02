/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.LoopParamLimit
import QED.ChainProof.SetDWardParamFeynman
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Positive-line majorants for the Euclidean Ward kernel -/

public section

open MeasureTheory Set Matrix Complex Filter MvPolynomial
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexPoint simplexSet simplexPoint_mem_stdSimplex)

namespace QED.ChainProof.SetDWard

theorem sd_measurable_loopParamShift {L n : ℕ} (a : Fin (n + 1) → Fin L → ℝ)
    (p : Fin (n + 1) → Fin 4 → ℝ) : Measurable (loopParamShift a p) := by
  have hZ : Continuous (simplexPoint : (Fin n → ℝ) → Fin (n + 1) → ℝ) :=
    continuous_pi QED.Integration.TwoLoop.continuous_simplexPoint
  have hA : Continuous fun x => symanzikMatrix a (simplexPoint x) := by
    refine continuous_matrix fun s t => ?_
    simp only [symanzikMatrix, of_apply]
    fun_prop
  have hInv : Measurable fun x => (symanzikMatrix a (simplexPoint x))⁻¹ := by
    refine Matrix.measurable_iff.mpr fun s t => ?_
    simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    exact hA.matrix_det.measurable.inv.mul (hA.matrix_adjugate.matrix_elem s t).measurable
  refine measurable_pi_iff.mpr fun s => measurable_pi_iff.mpr fun μ => ?_
  induction μ using Fin.cases with
  | zero =>
    simp only [loopParamShift, loopMomenta, Fin.cons_zero, energyShift, mulVec, dotProduct, coefVec]
    exact Finset.measurable_sum _ fun t _ => hInv.eval_matrix.mul (by fun_prop)
  | succ μ =>
    simp only [loopParamShift, loopMomenta, Fin.cons_succ, spatialShift, mulVec,
      dotProduct, coefVec]
    exact Finset.measurable_sum _ fun t _ => hInv.eval_matrix.mul (by fun_prop)

private theorem sd_measurable_translatedEval {L n : ℕ} (a : Fin (n + 1) → Fin L → ℝ)
    (p : Fin (n + 1) → Fin 4 → ℝ) (P : MvPolynomial (Fin L × Fin 4) ℂ) :
    Measurable (fun z : (Fin n → ℝ) × (Fin L → Fin 4 → ℝ) =>
      eval (fun j => wickArg z.2 j - (loopParamShift a p z.1 j.1 j.2 : ℂ)) P) := by
  have hW (j : Fin L × Fin 4) : Continuous fun ℓ => wickArg ℓ j := by
    by_cases hj : j.2 = 0 <;> simp only [wickArg, hj, ite_true, ite_false] <;> fun_prop
  have hShift := sd_measurable_loopParamShift a p
  refine P.continuous_eval.measurable.comp (measurable_pi_iff.mpr fun j => ?_)
  exact ((hW j).measurable.comp measurable_snd).sub
    (continuous_ofReal.measurable.comp
      (((measurable_pi_iff.mp ((measurable_pi_iff.mp hShift) j.1) j.2)).comp measurable_fst))

theorem sd_measurable_euclNumeratorKernel {L n : ℕ} (a : Fin (n + 1) → Fin L → ℝ)
    (p : Fin (n + 1) → Fin 4 → ℝ) (M : Fin (n + 1) → ℝ)
    (P : MvPolynomial (Fin L × Fin 4) ℂ) (ε : ℝ) :
    Measurable (fun z : (Fin n → ℝ) × (Fin L → Fin 4 → ℝ) =>
      euclNumeratorKernelLoopParam a p M P ε z.1 z.2) := by
  have hZ : Continuous (simplexPoint : (Fin n → ℝ) → Fin (n + 1) → ℝ) :=
    continuous_pi QED.Integration.TwoLoop.continuous_simplexPoint
  have hA : Continuous fun x => symanzikMatrix a (simplexPoint x) := by
    refine continuous_matrix fun s t => ?_
    simp only [symanzikMatrix, of_apply]
    fun_prop
  have hInv : Measurable fun x => (symanzikMatrix a (simplexPoint x))⁻¹ := by
    refine Matrix.measurable_iff.mpr fun s t => ?_
    simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    exact hA.matrix_det.measurable.inv.mul (hA.matrix_adjugate.matrix_elem s t).measurable
  have hV : Measurable fun x => symanzikV a p M (simplexPoint x) := by
    simp only [symanzikV, symanzikVector, QED.Integration.TwoLoop.minkowski_dot_eq]
    refine Measurable.sub (by fun_prop) (Finset.measurable_sum _ fun s _ =>
      Finset.measurable_sum _ fun t _ => hInv.eval_matrix.mul ?_)
    fun_prop
  have hQ : Continuous fun z : (Fin n → ℝ) × (Fin L → Fin 4 → ℝ) =>
      euclQuad (symanzikMatrix a (simplexPoint z.1)) z.2 := by
    simp only [euclQuad, symanzikMatrix, of_apply]
    fun_prop
  exact (sd_measurable_translatedEval a p P).mul
    (((continuous_ofReal.measurable.comp hQ.measurable).add
      (continuous_ofReal.measurable.comp (hV.comp measurable_fst))).sub
        measurable_const |>.pow_const _ |>.inv)

/-- The Euclidean quadratic form is the weighted sum of the line lengths squared. -/
theorem sd_euclQuad_eq_weighted_lineSquares {L n : ℕ} (a : Fin (n + 1) → Fin L → ℝ)
    (z : Fin (n + 1) → ℝ) (ℓ : Fin L → Fin 4 → ℝ) :
    euclQuad (symanzikMatrix a z) ℓ = ∑ i, z i * ∑ μ, (∑ s, a i s * ℓ s μ) ^ 2 := by
  simp only [euclQuad, symanzikMatrix, of_apply, pow_two, Finset.mul_sum, Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin 4))
    (t := Finset.univ (α := Fin (n + 1))),
    Finset.sum_comm (s := Finset.univ (α := Fin L))
    (t := Finset.univ (α := Fin (n + 1)))]
  exact Finset.sum_congr rfl fun i _ => by
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin L))
      (t := Finset.univ (α := Fin 4))]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun t _ => by ring

/-- Uniform numerator control by positive line factors gives the full Euclidean majorant
required by P2. -/
theorem sd_integrable_euclMajorant_of_positive_product {L n : ℕ}
    (a : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (P : MvPolynomial (Fin L × Fin 4) ℂ) {c : ℝ} (hc : 0 < c)
    (N : (Fin L → Fin 4 → ℝ) → ℝ) (hN : Measurable N) (hnn : ∀ ℓ, 0 ≤ N ℓ)
    (hEval : ∀ x ∈ simplexSet n, symanzikU a (simplexPoint x) ≠ 0 →
      ∀ ℓ, ‖eval (fun j => wickArg ℓ j - (loopParamShift a p x j.1 j.2 : ℂ)) P‖ ≤ N ℓ)
    (hspan : ∀ y : Fin L → ℝ, (∀ i, ∑ s, a i s * y s = 0) → y = 0)
    (hProd : Integrable fun ℓ => N ℓ * ∏ i, (c + ∑ μ, (∑ s, a i s * ℓ s μ) ^ 2)⁻¹) :
    Integrable (fun z : (Fin n → ℝ) × (Fin L → Fin 4 → ℝ) =>
      euclNumeratorMajorantLoopParam a p P c z.1 z.2)
      ((volume.restrict (simplexSet n)).prod volume) := by
  let D (i : Fin (n + 1)) (ℓ : Fin L → Fin 4 → ℝ) := c + ∑ μ, (∑ s, a i s * ℓ s μ) ^ 2
  have hD (i) (ℓ) : 0 < D i ℓ := by dsimp [D]; positivity
  have hDcont (i) : Continuous (D i) := by unfold D; fun_prop
  have hm : Measurable (fun z : (Fin n → ℝ) × (Fin L → Fin 4 → ℝ) =>
      N z.2 * ((∑ i, simplexPoint z.1 i * D i z.2) ^ (n + 1))⁻¹) := by
    refine (hN.comp measurable_snd).mul ?_
    have hcont (i : Fin (n + 1)) : Continuous fun x : Fin n → ℝ => simplexPoint x i :=
      QED.Integration.TwoLoop.continuous_simplexPoint i
    exact (Finset.measurable_sum _ fun i _ =>
      ((hcont i).measurable.comp measurable_fst).mul
        ((hDcont i).measurable.comp measurable_snd)).pow_const _ |>.inv
  have hi := sd_integrable_positive_simplex_majorant volume D N hD hnn hm hProd
  refine hi.mono' ?_ ?_
  · have hcont : Continuous fun z : (Fin n → ℝ) × (Fin L → Fin 4 → ℝ) =>
        euclQuad (symanzikMatrix a (simplexPoint z.1)) z.2 + c := by
      have hZ : Continuous (simplexPoint : (Fin n → ℝ) → Fin (n + 1) → ℝ) :=
        continuous_pi QED.Integration.TwoLoop.continuous_simplexPoint
      simp only [sd_euclQuad_eq_weighted_lineSquares]
      fun_prop
    exact ((sd_measurable_translatedEval a p P).norm.mul
      (hcont.measurable.pow_const _).inv).aestronglyMeasurable
  · have hAE : ∀ᵐ z ∂((volume.restrict (simplexSet n)).prod
        (volume : Measure (Fin L → Fin 4 → ℝ))),
        z.1 ∈ simplexSet n ∧ (symanzikMatrix a (simplexPoint z.1)).PosDef :=
      Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (ae_posDef_loopParam a hspan)
    filter_upwards [hAE] with z hz
    obtain ⟨hz0, hz1⟩ := simplexPoint_mem_stdSimplex hz.1
    have he : ∑ i, simplexPoint z.1 i * D i z.2 =
        euclQuad (symanzikMatrix a (simplexPoint z.1)) z.2 + c := by
      simp only [D, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hz1, one_mul,
        sd_euclQuad_eq_weighted_lineSquares, add_comm]
    have hsum : 0 < ∑ i, simplexPoint z.1 i * D i z.2 :=
      sd_positive_simplexDenom _ (fun i => hD i z.2) hz.1
    have hq : 0 < euclQuad (symanzikMatrix a (simplexPoint z.1)) z.2 + c := he ▸ hsum
    rw [euclNumeratorMajorantLoopParam, Real.norm_of_nonneg (by positivity), he]
    exact mul_le_mul_of_nonneg_right (hEval z.1 hz.1 hz.2.det_pos.ne' z.2) (by positivity)

end QED.ChainProof.SetDWard

end
