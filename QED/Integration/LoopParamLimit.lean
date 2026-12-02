/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.LoopParamNumerator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Removing the imaginary regulator in the parametric integral

A positive lower bound for the Symanzik remainder supplies the Euclidean pointwise
bound. Integrability of the resulting regulator-independent majorant is the
power-counting hypothesis.
-/

public section

open Complex MeasureTheory Set Matrix Filter
open scoped Topology

namespace QED.Integration.LoopParam

open Feynman (simplexSet simplexPoint)
open LoopWick (euclQuad wickArg)

variable {L m : ℕ}

variable (α : Fin (m + 1) → Fin L → ℝ) (p : Fin (m + 1) → Fin 4 → ℝ)
  (M : Fin (m + 1) → ℝ) (P : MvPolynomial (Fin L × Fin 4) ℂ)

/-- Absolute Euclidean power-counting majorant for the translated numerator. -/
@[expose] noncomputable def euclNumeratorMajorantLoopParam (c : ℝ) (x : Fin m → ℝ)
    (ℓE : Fin L → Fin 4 → ℝ) : ℝ :=
  ‖MvPolynomial.eval (fun j => wickArg ℓE j - (loopParamShift α p x j.1 j.2 : ℂ)) P‖ *
    ((euclQuad (symanzikMatrix α (simplexPoint x)) ℓE + c) ^ (m + 1))⁻¹

/-- The regulator-free parametric value of the translated numerator. -/
@[expose] noncomputable def pvL : ℂ :=
  (m.factorial : ℂ) * ∫ x in simplexSet m,
    I ^ L * ∫ ℓE, euclNumeratorKernelLoopParam α p M P 0 x ℓE

private theorem euclQuad_nonneg_loopParam {A : Matrix (Fin L) (Fin L) ℝ}
    (hA : A.PosDef) (ℓ : Fin L → Fin 4 → ℝ) : 0 ≤ euclQuad A ℓ := by
  have heq : euclQuad A ℓ =
      ∑ μ : Fin 4, (fun s => ℓ s μ) ⬝ᵥ A *ᵥ (fun s => ℓ s μ) := by
    simp only [euclQuad, dotProduct, mulVec, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ (α := Fin 4)) (t := Finset.univ (α := Fin L))]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm (s := Finset.univ (α := Fin 4)) (t := Finset.univ (α := Fin L))]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun μ _ => by ring
  rw [heq]
  exact Finset.sum_nonneg fun μ _ => quadratic_nonneg_loopParam hA _

private theorem measurable_euclNumeratorKernel_loopParam (ε : ℝ) :
    Measurable (fun q : (Fin m → ℝ) × (Fin L → Fin 4 → ℝ) =>
      euclNumeratorKernelLoopParam α p M P ε q.1 q.2) := by
  have hZ : Continuous (simplexPoint : (Fin m → ℝ) → Fin (m + 1) → ℝ) :=
    continuous_pi TwoLoop.continuous_simplexPoint
  have hA : Continuous fun x => symanzikMatrix α (simplexPoint x) := by
    refine continuous_matrix fun s t => ?_
    simp only [symanzikMatrix, of_apply]
    fun_prop
  have hInv : Measurable fun x => (symanzikMatrix α (simplexPoint x))⁻¹ := by
    refine Matrix.measurable_iff.mpr fun s t => ?_
    simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    exact hA.matrix_det.measurable.inv.mul (hA.matrix_adjugate.matrix_elem s t).measurable
  have hShift : Measurable (loopParamShift α p) := by
    refine measurable_pi_iff.mpr fun s => measurable_pi_iff.mpr fun μ => ?_
    induction μ using Fin.cases with
    | zero =>
      simp only [loopParamShift, loopMomenta, Fin.cons_zero, energyShift, mulVec, dotProduct,
        coefVec]
      exact Finset.measurable_sum _ fun t _ => hInv.eval_matrix.mul (by fun_prop)
    | succ μ =>
      simp only [loopParamShift, loopMomenta, Fin.cons_succ, spatialShift, mulVec, dotProduct,
        coefVec]
      exact Finset.measurable_sum _ fun t _ => hInv.eval_matrix.mul (by fun_prop)
  have hV : Measurable fun x => symanzikV α p M (simplexPoint x) := by
    simp only [symanzikV, symanzikVector, TwoLoop.minkowski_dot_eq]
    refine Measurable.sub (by fun_prop) (Finset.measurable_sum _ fun s _ =>
      Finset.measurable_sum _ fun t _ => hInv.eval_matrix.mul ?_)
    fun_prop
  have hQ : Continuous fun q : (Fin m → ℝ) × (Fin L → Fin 4 → ℝ) =>
      euclQuad (symanzikMatrix α (simplexPoint q.1)) q.2 := by
    simp only [euclQuad, symanzikMatrix, of_apply]
    fun_prop
  have hW (j : Fin L × Fin 4) : Continuous fun ℓ => wickArg ℓ j := by
    by_cases hj : j.2 = 0 <;> simp only [wickArg, hj, ite_true, ite_false] <;> fun_prop
  unfold euclNumeratorKernelLoopParam
  refine Measurable.mul ((MvPolynomial.continuous_eval P).measurable.comp ?_) ?_
  · refine measurable_pi_iff.mpr fun j => ?_
    exact ((hW j).measurable.comp measurable_snd).sub
      (continuous_ofReal.measurable.comp
        (((measurable_pi_iff.mp ((measurable_pi_iff.mp hShift) j.1) j.2)).comp measurable_fst))
  · exact (((continuous_ofReal.measurable.comp hQ.measurable).add
      (continuous_ofReal.measurable.comp (hV.comp measurable_fst))).sub
        measurable_const).pow_const _ |>.inv

private theorem norm_euclNumeratorKernel_le_loopParam {c : ℝ} (hc : 0 < c)
    {x : Fin m → ℝ} (hx : (symanzikMatrix α (simplexPoint x)).PosDef)
    (hV : c ≤ symanzikV α p M (simplexPoint x)) (ε : ℝ) (ℓ : Fin L → Fin 4 → ℝ) :
    ‖euclNumeratorKernelLoopParam α p M P ε x ℓ‖ ≤
      euclNumeratorMajorantLoopParam α p P c x ℓ := by
  let Q := euclQuad (symanzikMatrix α (simplexPoint x)) ℓ
  let V := symanzikV α p M (simplexPoint x)
  let Z : ℂ := (Q : ℂ) + (V : ℂ) - (ε : ℂ) * I
  have hQ : 0 ≤ Q := euclQuad_nonneg_loopParam hx ℓ
  have hZ : Q + c ≤ ‖Z‖ := by
    calc
      Q + c ≤ Q + V := add_le_add_right hV _
      _ = Z.re := by simp [Z]
      _ ≤ ‖Z‖ := re_le_norm Z
  simp only [euclNumeratorKernelLoopParam, euclNumeratorMajorantLoopParam, norm_mul, norm_inv,
    norm_pow]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hZ _)

/-- Continuity of the parametric expression under an integrable Euclidean power bound. -/
theorem tendsto_parametricNumerator_loopParam
    (hspan : ∀ y : Fin L → ℝ, (∀ i, ∑ s, α i s * y s = 0) → y = 0)
    {c : ℝ} (hc : 0 < c)
    (hV : ∀ x ∈ simplexSet m, symanzikU α (simplexPoint x) ≠ 0 →
      c ≤ symanzikV α p M (simplexPoint x))
    (hDom : Integrable (fun q : (Fin m → ℝ) × (Fin L → Fin 4 → ℝ) =>
      euclNumeratorMajorantLoopParam α p P c q.1 q.2)
      ((volume.restrict (simplexSet m)).prod volume)) :
    Tendsto (fun ε : ℝ => (m.factorial : ℂ) * ∫ x in simplexSet m,
      I ^ L * ∫ ℓE, euclNumeratorKernelLoopParam α p M P ε x ℓE) (𝓝 0) (𝓝 (pvL α p M P)) := by
  let μ := volume.restrict (simplexSet m)
  let F (ε : ℝ) (q : (Fin m → ℝ) × (Fin L → Fin 4 → ℝ)) :=
    euclNumeratorKernelLoopParam α p M P ε q.1 q.2
  have hPD : ∀ᵐ q ∂(μ.prod (volume : Measure (Fin L → Fin 4 → ℝ))),
      q.1 ∈ simplexSet m ∧ (symanzikMatrix α (simplexPoint q.1)).PosDef :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (ae_posDef_loopParam α hspan)
  have hbound (ε : ℝ) : ∀ᵐ q ∂(μ.prod volume),
      ‖F ε q‖ ≤ euclNumeratorMajorantLoopParam α p P c q.1 q.2 := by
    filter_upwards [hPD] with q ⟨hq, hA⟩
    exact norm_euclNumeratorKernel_le_loopParam α p M P hc hA (hV _ hq hA.det_pos.ne') ε _
  have hmeas (ε : ℝ) : AEStronglyMeasurable (F ε) (μ.prod volume) :=
    (measurable_euclNumeratorKernel_loopParam α p M P ε).aestronglyMeasurable
  have hint (ε : ℝ) : Integrable (F ε) (μ.prod volume) := hDom.mono' (hmeas ε) (hbound ε)
  have hdct : Tendsto (fun ε => ∫ q, F ε q ∂μ.prod volume) (𝓝 0)
      (𝓝 (∫ q, F 0 q ∂μ.prod volume)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall hmeas) (Eventually.of_forall hbound) hDom ?_
    filter_upwards [hPD] with q ⟨hq, hA⟩
    have hQ := euclQuad_nonneg_loopParam hA q.2
    have hV' := hV _ hq hA.det_pos.ne'
    have hne : (euclQuad (symanzikMatrix α (simplexPoint q.1)) q.2 : ℂ) +
        (symanzikV α p M (simplexPoint q.1) : ℂ) - ((0 : ℝ) : ℂ) * I ≠ 0 := by
      intro h
      have hh := congrArg Complex.re h
      simp only [add_re, ofReal_re, ofReal_zero, zero_mul, zero_re, sub_zero] at hh
      linarith
    have hcont : ContinuousAt (fun ε : ℝ => F ε q) 0 := by
      unfold F euclNumeratorKernelLoopParam
      exact continuousAt_const.mul ((ContinuousAt.pow (by fun_prop) _).inv₀ (pow_ne_zero _ hne))
    exact hcont
  have heq (ε : ℝ) : (m.factorial : ℂ) * (I ^ L * ∫ q, F ε q ∂μ.prod volume) =
      (m.factorial : ℂ) * ∫ x in simplexSet m,
        I ^ L * ∫ ℓE, euclNumeratorKernelLoopParam α p M P ε x ℓE := by
    rw [integral_prod _ (hint ε), integral_const_mul]
  change Tendsto _ _ (𝓝 ((m.factorial : ℂ) * ∫ x in simplexSet m, I ^ L * ∫ ℓE,
    euclNumeratorKernelLoopParam α p M P 0 x ℓE))
  simpa only [heq] using (tendsto_const_nhds.mul (tendsto_const_nhds.mul hdct) :
    Tendsto (fun ε => (m.factorial : ℂ) * (I ^ L * ∫ q, F ε q ∂μ.prod volume)) _
      (𝓝 ((m.factorial : ℂ) * (I ^ L * ∫ q, F 0 q ∂μ.prod volume))))

/-- The energy-first integral tends to the regulator-free parametric value. -/
theorem tendsto_jointEnergyFirstIntegral_eval_prod_inv_lineDenom_of_integrable
    (hdeg : P.totalDegree + 4 * L < 2 * (m + 1))
    (hspan : ∀ y : Fin L → ℝ, (∀ i, ∑ s, α i s * y s = 0) → y = 0)
    (hOuter : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      Integrable (fun v : Fin L → Fin 3 → ℝ => ∫ t : Fin L → ℝ,
        loopParamEval P (loopMomenta t v) * ∏ i, (lineDenom α p M ε i (loopMomenta t v))⁻¹))
    (hEnergy : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᵐ v : Fin L → Fin 3 → ℝ, Integrable
      (fun q : (Fin m → ℝ) × (Fin L → ℝ) => energyNumeratorKernelLoopParam α p M P ε q.1 q.2 v)
      ((volume.restrict (simplexSet m)).prod volume))
    (hSpace : ∀ᶠ ε : ℝ in 𝓝[>] 0, Integrable
      (fun q : (Fin m → ℝ) × (Fin L → Fin 3 → ℝ) =>
        energyNumeratorValueLoopParam α p M P ε q.1 q.2)
      ((volume.restrict (simplexSet m)).prod volume))
    {c : ℝ} (hc : 0 < c)
    (hV : ∀ x ∈ simplexSet m, symanzikU α (simplexPoint x) ≠ 0 →
      c ≤ symanzikV α p M (simplexPoint x))
    (hDom : Integrable (fun q : (Fin m → ℝ) × (Fin L → Fin 4 → ℝ) =>
      euclNumeratorMajorantLoopParam α p P c q.1 q.2)
      ((volume.restrict (simplexSet m)).prod volume)) :
    Tendsto (fun ε : ℝ => QED.TwoLoop.jointEnergyFirstIntegral L
      (fun ℓ => loopParamEval P ℓ * ∏ i, (lineDenom α p M ε i ℓ)⁻¹))
      (𝓝[>] 0) (𝓝 (pvL α p M P)) := by
  refine ((tendsto_parametricNumerator_loopParam α p M P hspan hc hV hDom).mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [hOuter, hEnergy, hSpace, self_mem_nhdsWithin] with ε hO hE hS hε
  exact (jointEnergyFirstIntegral_eval_prod_inv_lineDenom_of_integrable
    α p M P hε hdeg hspan hO hE hS).symm

end QED.Integration.LoopParam
