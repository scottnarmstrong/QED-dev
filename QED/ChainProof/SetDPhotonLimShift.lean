/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPhotonLimGrouping
public import QED.Integration.LoopParamNumerator
import QED.ChainProof.SetDWardParamShiftBound

/-! # The row variances and time shifts in soft kinematics -/

public section

open Matrix
open QED.Integration.LoopParam
open QED.Integration.Feynman (simplexPoint)
open QED.Integration.TwoLoop (mergeWeights)

namespace QED.ChainProof.SetDWard

/-- Each row variance is the corresponding adjugate numerator divided by the Gram determinant. -/
theorem sd_soft_variance_eq (o : Bool) (z : Fin 8 → ℝ) (i : Fin 8) :
    sdSoftAlpha o i ⬝ᵥ (symanzikMatrix (sdSoftAlpha o) z)⁻¹ *ᵥ sdSoftAlpha o i =
      sdSoftEval (sdSoftHTerms o i) z / symanzikU (sdSoftAlpha o) z := by
  rw [← sd_softH_eval, Matrix.inv_def, Ring.inverse_eq_inv', smul_mulVec, dotProduct_smul,
    smul_eq_mul, div_eq_inv_mul]
  rfl

/-- The soft completion shift is parallel to the time axis. -/
theorem sd_soft_loopParamShift_spatial_zero {n : ℕ} (c : Fin (n + 1) → Fin 8)
    (o : Bool) (m : ℝ) (x : Fin n → ℝ) (r s : Fin 3) :
    loopParamShift (sdSoftAlpha o ∘ c) (sdSoftOffset m ∘ c) x r s.succ = 0 := by
  simp [loopParamShift, loopMomenta, spatialShift, sdSoftOffset, coefVec, mulVec,
    dotProduct]

/-- The coefficient of the external mass in a grouped row shift. -/
@[expose] noncomputable def sdSoftLineShift (o : Bool) (z : Fin 8 → ℝ) (i : Fin 8) : ℝ :=
  sdSoftAlpha o i ⬝ᵥ (symanzikMatrix (sdSoftAlpha o) z)⁻¹ *ᵥ
    coefVec (sdSoftAlpha o) z sdSoftTime

theorem sd_softLineShift_eq (o : Bool) (z : Fin 8 → ℝ) (i : Fin 8) :
    sdSoftLineShift o z i =
      sdSoftEval (sdSoftSTerms o i) z / symanzikU (sdSoftAlpha o) z := by
  rw [sdSoftLineShift, ← sd_softS_eval, Matrix.inv_def, Ring.inverse_eq_inv',
    smul_mulVec, dotProduct_smul, smul_eq_mul, div_eq_inv_mul]
  rfl

/-- Contracting the square-completion shift with a row gives the grouped time shift. -/
theorem sd_soft_loopParamShift_time {n : ℕ} (c : Fin (n + 1) → Fin 8)
    (o : Bool) (m : ℝ) (x : Fin n → ℝ) (i : Fin 8) :
    (∑ k, sdSoftAlpha o i k *
      loopParamShift (sdSoftAlpha o ∘ c) (sdSoftOffset m ∘ c) x k 0) =
      m * sdSoftLineShift o (mergeWeights c (simplexPoint x)) i := by
  let z := simplexPoint x
  have ht :
      (fun i => (sdSoftOffset m ∘ c) i 0) = (fun j => m * sdSoftTime j) ∘ c := rfl
  have hb : coefVec (sdSoftAlpha o) (mergeWeights c z) (fun j => m * sdSoftTime j) =
      m • coefVec (sdSoftAlpha o) (mergeWeights c z) sdSoftTime := by
    funext k
    simp only [coefVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  change sdSoftAlpha o i ⬝ᵥ (symanzikMatrix (sdSoftAlpha o ∘ c) z)⁻¹ *ᵥ
      coefVec (sdSoftAlpha o ∘ c) z (fun i => (sdSoftOffset m ∘ c) i 0) = _
  rw [ht, sd_symanzikMatrix_merge, sd_coefVec_merge, hb, mulVec_smul, dotProduct_smul,
    smul_eq_mul, sdSoftLineShift]

/-- The shifted affine part stays uniformly bounded, including for the two
open-line numerators where no improved order is needed. -/
theorem sd_softLineShift_bounded (o : Bool) (i : Fin 8) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Fin 8 → ℝ, (∀ j, 0 ≤ z j) →
      symanzikU (sdSoftAlpha o) z ≠ 0 → |sdSoftLineShift o z i| ≤ C := by
  classical
  have h (k : Fin 3) := sd_coefficient_shift_bounded (sdSoftAlpha o) sdSoftTime k
  choose D hD hb using h
  let C := ∑ k, |sdSoftAlpha o i k| * D k
  refine ⟨C, Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (hD k), ?_⟩
  intro z hz hdet
  unfold sdSoftLineShift dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hb k z hz hdet) (abs_nonneg _)

end QED.ChainProof.SetDWard

end
