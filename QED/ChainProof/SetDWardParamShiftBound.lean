/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardParamGram
public import QED.Integration.LoopParamAlgebra
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Uniform bounds for weighted least-squares shifts in the Ward integrals -/

public section

open Matrix Finset
open QED.Integration.LoopParam

namespace QED.ChainProof.SetDWard

private theorem sd_weightedGram_self {L n : ℕ} (a : Fin (n + 1) → Fin L → ℝ)
    (z : Fin (n + 1) → ℝ) :
    sdWeightedGram z (Matrix.of a) (Matrix.of a) = symanzikMatrix a z := by
  ext j k
  simp only [sdWeightedGram, symanzikMatrix, Matrix.of_apply]
  exact sum_congr rfl fun i _ => by ring

/-- Nonnegative weights make the first Symanzik polynomial nonnegative. -/
theorem sd_symanzikU_nonneg {L n : ℕ} (a : Fin (n + 1) → Fin L → ℝ)
    (z : Fin (n + 1) → ℝ) (hz : ∀ i, 0 ≤ z i) : 0 ≤ symanzikU a z := by
  have hn : (0 : ℝ) < ((Fintype.card (Fin L)).factorial : ℝ) := by positivity
  apply nonneg_of_mul_nonneg_right _ hn
  change 0 ≤ _ * (symanzikMatrix a z).det
  rw [← sd_weightedGram_self a z, sd_factorial_det_weightedGram]
  simp only [mul_assoc, ← pow_two]
  exact sum_nonneg fun f _ => mul_nonneg (prod_nonneg fun j _ => hz (f j)) (sq_nonneg _)

/-- Cramer's rule with weighted Gram expansions bounds the shift independently of the weights. -/
theorem sd_coefficient_shift_bounded {L n : ℕ} (a : Fin (n + 1) → Fin L → ℝ)
    (b : Fin (n + 1) → ℝ) (j : Fin L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Fin (n + 1) → ℝ, (∀ i, 0 ≤ z i) →
      symanzikU a z ≠ 0 → |((symanzikMatrix a z)⁻¹ *ᵥ coefVec a z b) j| ≤ K := by
  classical
  let A := Matrix.of a
  let B := A.updateCol j b
  let d (f : Fin L → Fin (n + 1)) := (A.submatrix f id).det
  let e (f : Fin L → Fin (n + 1)) := (B.submatrix f id).det
  let K := ∑ f, |e f| / |d f|
  have hK : 0 ≤ K := sum_nonneg fun _ _ => div_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨K, hK, fun z hz hu => ?_⟩
  have hU : 0 < symanzikU a z := lt_of_le_of_ne (sd_symanzikU_nonneg a z hz) hu.symm
  have hAB : sdWeightedGram z A B = (symanzikMatrix a z).updateCol j (coefVec a z b) := by
    ext x y
    by_cases h : y = j
    · subst y
      simp only [sdWeightedGram, Matrix.of_apply, B, Matrix.updateCol_self, A, coefVec]
      exact sum_congr rfl fun i _ => by ring
    · simp only [sdWeightedGram, Matrix.of_apply, B, Matrix.updateCol_ne h, A, symanzikMatrix]
      exact sum_congr rfl fun i _ => by ring
  let N := ((Fintype.card (Fin L)).factorial : ℝ)
  have hN : 0 < N := by dsimp [N]; positivity
  have hAB' : N * (sdWeightedGram z A B).det =
      ∑ f, (∏ x, z (f x)) * d f * e f := sd_factorial_det_weightedGram _ _ _
  have hAA' : N * symanzikU a z = ∑ f, (∏ x, z (f x)) * d f ^ 2 := by
    change N * (symanzikMatrix a z).det = _
    rw [← sd_weightedGram_self a z]
    simpa only [d, A, mul_assoc, ← pow_two] using sd_factorial_det_weightedGram z A A
  have hd (f : Fin L → Fin (n + 1)) : |d f * e f| ≤ K * d f ^ 2 := by
    by_cases h : d f = 0
    · simp [h]
    have hratio : |e f| / |d f| ≤ K :=
      single_le_sum (f := fun g => |e g| / |d g|)
        (fun _ _ => div_nonneg (abs_nonneg _) (abs_nonneg _)) (mem_univ f)
    have h' := mul_le_mul_of_nonneg_right ((div_le_iff₀ (abs_pos.mpr h)).mp hratio)
      (abs_nonneg (d f))
    simpa only [abs_mul, mul_assoc, ← pow_two, sq_abs, mul_comm (|e f|) (|d f|)] using h'
  have hb : |N * (sdWeightedGram z A B).det| ≤ K * (N * symanzikU a z) := by
    rw [hAB', hAA', mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun f _ => ?_)
    have hw : 0 ≤ ∏ x, z (f x) := prod_nonneg fun x _ => hz (f x)
    simpa only [mul_assoc, abs_mul, abs_of_nonneg hw, mul_left_comm K] using
      mul_le_mul_of_nonneg_left (hd f) hw
  have hcr := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer (symanzikMatrix a z)
    (coefVec a z b) (isUnit_iff_ne_zero.mpr hu)) j
  change symanzikU a z * ((symanzikMatrix a z)⁻¹ *ᵥ coefVec a z b) j =
    ((symanzikMatrix a z).updateCol j (coefVec a z b)).det at hcr
  rw [hAB, ← hcr, abs_mul, abs_mul, abs_of_nonneg hN.le, abs_of_nonneg hU.le] at hb
  rw [← mul_assoc, mul_comm K] at hb
  exact le_of_mul_le_mul_left hb (mul_pos hN hU)

end QED.ChainProof.SetDWard

end
