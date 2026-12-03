/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelGaussian
public import QED.ChainProof.SetDModelPositiveLaplace
public import QED.ChainProof.SetDPhotonLimParity
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Schwinger exchange for the centered-even parametric word

At a fixed simplex point the original and centered-even loop integrals have
the same value. Joint integrability of the centered-even kernel is used for
the radial exchange, as in the on-shell photon-limit bounds.
-/

public section

open Complex Matrix MeasureTheory MvPolynomial Filter Set
open QED.Integration.LoopParam
open QED.Integration.LoopWick (euclQuad wickArg)
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.ChainProof.SetDWard (sdEvenWickNumerator sdEvenWickKernel sd_pvL_eq_evenWick)

namespace QED.ChainProof.SetDModel

/-- The completed-square denominator on one projective ray. -/
@[expose] noncomputable def sdModelParamDenominator {L m : ℕ}
    (a : Fin (m + 1) → Fin L → ℝ) (p : Fin (m + 1) → Fin 4 → ℝ)
    (M : Fin (m + 1) → ℝ) (x : Fin m → ℝ) (ℓ : Fin L → Fin 4 → ℝ) : ℝ :=
  euclQuad (symanzikMatrix a (simplexPoint x)) ℓ + symanzikV a p M (simplexPoint x)

theorem sdModel_measurable_paramData {L m : ℕ}
    (a : Fin (m + 1) → Fin L → ℝ) (p : Fin (m + 1) → Fin 4 → ℝ)
    (M : Fin (m + 1) → ℝ) (P : MvPolynomial (Fin L × Fin 4) ℂ) :
    Measurable (fun q : (Fin m → ℝ) × (Fin L → Fin 4 → ℝ) =>
      sdModelParamDenominator a p M q.1 q.2) ∧
    Measurable (fun q : (Fin m → ℝ) × (Fin L → Fin 4 → ℝ) =>
      sdEvenWickNumerator a p P q.1 q.2) := by
  have hZ : Continuous (simplexPoint : (Fin m → ℝ) → Fin (m + 1) → ℝ) :=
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
  have hQ : Continuous fun q : (Fin m → ℝ) × (Fin L → Fin 4 → ℝ) =>
      euclQuad (symanzikMatrix a (simplexPoint q.1)) q.2 := by
    simp only [euclQuad, symanzikMatrix, of_apply]
    fun_prop
  refine ⟨hQ.measurable.add (hV.comp measurable_fst), ?_⟩
  have hShift : Measurable (loopParamShift a p) := by
    refine measurable_pi_iff.mpr fun s => measurable_pi_iff.mpr fun i => ?_
    induction i using Fin.cases with
    | zero =>
      simp only [loopParamShift, loopMomenta, Fin.cons_zero, energyShift, mulVec, dotProduct,
        coefVec]
      exact Finset.measurable_sum _ fun t _ => hInv.eval_matrix.mul (by fun_prop)
    | succ i =>
      simp only [loopParamShift, loopMomenta, Fin.cons_succ, spatialShift, mulVec, dotProduct,
        coefVec]
      exact Finset.measurable_sum _ fun t _ => hInv.eval_matrix.mul (by fun_prop)
  have hW (j : Fin L × Fin 4) : Continuous fun ℓ => wickArg ℓ j := by
    by_cases hj : j.2 = 0 <;> simp only [wickArg, hj, ite_true, ite_false] <;> fun_prop
  have hN (T : (Fin L → Fin 4 → ℝ) → (Fin L → Fin 4 → ℝ)) (hT : Measurable T) :
      Measurable (fun q : (Fin m → ℝ) × (Fin L → Fin 4 → ℝ) =>
        eval (fun j => wickArg (T q.2) j - (loopParamShift a p q.1 j.1 j.2 : ℂ)) P) := by
    apply (MvPolynomial.continuous_eval P).measurable.comp
    refine measurable_pi_iff.mpr fun j => ?_
    exact ((hW j).measurable.comp (hT.comp measurable_snd)).sub
      (continuous_ofReal.measurable.comp
        (((measurable_pi_iff.mp ((measurable_pi_iff.mp hShift) j.1)) j.2).comp measurable_fst))
  exact ((hN id measurable_id).add (hN Neg.neg measurable_neg)).div_const _

/-- Convert the centered-even simplex word to normalized Schwinger ray moments
under positivity on the open simplex and joint absolute integrability. -/
theorem sdModel_pvL_eq_normalizedRayMoment_of_pos {L m : ℕ}
    (a : Fin (m + 1) → Fin L → ℝ) (p : Fin (m + 1) → Fin 4 → ℝ)
    (M : Fin (m + 1) → ℝ) (P : MvPolynomial (Fin L × Fin 4) ℂ)
    (hspan : ∀ y : Fin L → ℝ, (∀ i, ∑ s, a i s * y s = 0) → y = 0)
    (hV : ∀ x, (∀ i, 0 < simplexPoint x i) → 0 < symanzikV a p M (simplexPoint x))
    (hP : P.totalDegree + 4 * L < 2 * (m + 1))
    (hI : Integrable (fun q : (Fin m → ℝ) × (Fin L → Fin 4 → ℝ) =>
        sdEvenWickKernel a p M P q.1 q.2) ((volume.restrict (simplexSet m)).prod volume)) :
    pvL a p M P = (I ^ L * (Real.pi : ℂ) ^ (2 * L)) *
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ m *
        ∫ x in simplexSet m, sdModelNormalizedRayMoment L volume
          (sdModelParamDenominator a p M) (sdEvenWickNumerator a p P) x t := by
  let μ := volume.restrict (simplexSet m)
  have hpd := ae_posDef_loopParam a hspan
  have hz : ∀ᵐ x ∂μ, ∀ i, simplexPoint x i ≠ 0 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Eventually.of_forall fun x i => by
        have h : simplexPoint x i = 1 := by
          simpa only [Fin.eq_zero i, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] using
            QED.Integration.TwoLoop.sum_simplexPoint x
        rw [h]
        exact one_ne_zero
    · exact ae_mono Measure.restrict_le_self (QED.Integration.TwoLoop.ae_simplexPoint_ne_zero hm)
  have hpos : ∀ᵐ x ∂μ, (symanzikMatrix a (simplexPoint x)).PosDef ∧
      0 < symanzikV a p M (simplexPoint x) := by
    filter_upwards [hpd, hz] with x hx hzx
    exact ⟨hx.2, hV x (fun i => lt_of_le_of_ne
      ((QED.Integration.Feynman.simplexPoint_mem_stdSimplex hx.1).1 i) (hzx i).symm)⟩
  have hi : ∀ᵐ x ∂μ, Integrable (euclNumeratorKernelLoopParam a p M P 0 x) := by
    filter_upwards [hpos] with x hx
    exact sdModel_integrable_fixed_of_pos a p M P x hx.1 hx.2 hP
  have hD₁ : ∀ᵐ q : (Fin m → ℝ) × (Fin L → Fin 4 → ℝ) ∂μ.prod volume,
      (symanzikMatrix a (simplexPoint q.1)).PosDef ∧
        0 < symanzikV a p M (simplexPoint q.1) :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hpos
  have hD : ∀ᵐ q : (Fin m → ℝ) × (Fin L → Fin 4 → ℝ) ∂μ.prod volume,
      0 < sdModelParamDenominator a p M q.1 q.2 := by
    filter_upwards [hD₁] with q hq
    exact add_pos_of_nonneg_of_pos (sdModel_euclQuad_nonneg hq.1 q.2) hq.2
  have hkernel (x ℓ) :
      sdEvenWickKernel a p M P x ℓ = sdEvenWickNumerator a p P x ℓ *
        ((sdModelParamDenominator a p M x ℓ : ℂ) ^ (m + 1))⁻¹ := by
    simp only [sdEvenWickKernel, sdModelParamDenominator, ofReal_add]
  obtain ⟨hmD, hmN⟩ := sdModel_measurable_paramData a p M P
  have hh := sdModel_integral_normalizedRayMoment_of_pos L m (sdModelParamDenominator a p M)
    (sdEvenWickNumerator a p P) (fun _ => 1) hD hmD hmN measurable_const
    (by simpa only [one_mul, ← hkernel] using hI)
  rw [sd_pvL_eq_evenWick a p M P hi]
  simp_rw [hkernel, integral_const_mul]
  simpa only [one_mul, mul_assoc] using hh

end QED.ChainProof.SetDModel
