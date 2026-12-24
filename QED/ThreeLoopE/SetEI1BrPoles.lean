/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BrLetters
import Mathlib.Tactic.FieldSimp

/-!
# The factors of the pole coefficients of the common table

The denominators of the coefficients `i1IdCoef` of the rows are products of linear functions of `u`
(`i1Id_den_forms`) that do not vanish outside the roots (`i1Id_den_ne`).
-/

@[expose] public section

namespace QED.ThreeLoopE

variable {h D k m u : ℝ}

/-- The factors of the coefficients `i1IdCoef`, with the zeros visible. -/
theorem i1Id_den_forms (h D k u : ℝ) :
    u * D + u * k + h = h + u * (D + k) ∧
    u * h * D + u * h * k + u * D ^ 2 + u * D * k - h * k = u * ((h + D) * (D + k)) - h * k ∧
    u * D * k + u * k ^ 2 + h * D + 2 * h * k + D ^ 2 + 2 * D * k + k ^ 2 =
      u * (k * (D + k)) + ((h + D) * (D + k) + h * k + k * (D + k)) ∧
    u * h * k - h * D - h * k - D ^ 2 - D * k = u * (h * k) - (h + D) * (D + k) ∧
    u * D ^ 2 + u * D * k - h * k = u * (D * (D + k)) - h * k ∧
    u * h ^ 2 + 2 * u * h * D + 2 * u * h * k + u * D ^ 2 + u * D * k + h ^ 2 + h * D =
      u * lkQ h D k + h * (h + D) ∧
    u * k + h + D = u * k + (h + D) ∧
    u * h * D + u * h * k + u * D ^ 2 + u * D * k + h * D = u * ((h + D) * (D + k)) + h * D ∧
    u * h * D * k + u * h * k ^ 2 + u * D ^ 2 * k + u * D * k ^ 2 + h * D ^ 2 + 3 * h * D * k +
      h * k ^ 2 + D ^ 3 + 2 * D ^ 2 * k + D * k ^ 2 = u * (k * (D + k) * (h + D)) +
        (h * D ^ 2 + 3 * h * D * k + h * k ^ 2 + D ^ 3 + 2 * D ^ 2 * k + D * k ^ 2) ∧
    u * h ^ 2 * D + 2 * u * h * D ^ 2 + 2 * u * h * D * k + u * D ^ 3 + u * D ^ 2 * k -
      2 * h ^ 2 * k - h * D * k = u * (D * lkQ h D k) - h * k * (2 * h + D) ∧
    u * h ^ 2 * k + 2 * u * h * D * k + 2 * u * h * k ^ 2 + u * D ^ 2 * k + u * D * k ^ 2 +
      h ^ 2 * D + 3 * h ^ 2 * k + 2 * h * D ^ 2 + 5 * h * D * k + 2 * h * k ^ 2 + D ^ 3 +
      2 * D ^ 2 * k + D * k ^ 2 = u * (k * lkQ h D k) + (h ^ 2 * D + 3 * h ^ 2 * k +
        2 * h * D ^ 2 + 5 * h * D * k + 2 * h * k ^ 2 + D ^ 3 + 2 * D ^ 2 * k + D * k ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try unfold lkQ) <;> ring

/-- A linear function of `u` that vanishes at the root of a kernel. -/
theorem i1Id_lin_ne (hu : 0 < u) (huL : u ∉ i1IdL h D k m) {j : ℕ} (hj : j < 21) {M N : ℝ}
    (hM : M ≠ 0) (hK : i1IdKer h D k m j * M = N) : u * M + N ≠ 0 := by
  rw [← hK, ← add_mul]
  exact mul_ne_zero (i1Id_add_ne hu huL hj) hM

/-- **The factors do not vanish outside the roots.** -/
theorem i1Id_den_ne (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0)
    (hu : 0 < u) (huL : u ∉ i1IdL h D k m) :
    u * ((h + D) * (D + k)) - h * k ≠ 0 ∧ u * (h * k) - (h + D) * (D + k) ≠ 0 ∧
    u * (D * (D + k)) - h * k ≠ 0 ∧ u * ((h + D) * (D + k)) + h * D ≠ 0 ∧
    u * (k * (D + k) * (h + D)) +
      (h * D ^ 2 + 3 * h * D * k + h * k ^ 2 + D ^ 3 + 2 * D ^ 2 * k + D * k ^ 2) ≠ 0 ∧
    u * (D * lkQ h D k) - h * k * (2 * h + D) ≠ 0 ∧
    u * (k * lkQ h D k) + (h ^ 2 * D + 3 * h ^ 2 * k + 2 * h * D ^ 2 + 5 * h * D * k +
      2 * h * k ^ 2 + D ^ 3 + 2 * D ^ 2 * k + D * k ^ 2) ≠ 0 ∧
    u * (D * (h + D + k)) - h * k ≠ 0 ∧ u - 1 ≠ 0 ∧ h * (h + D) - u * (k * (D + k)) ≠ 0 := by
  have hQ := lkQ_pos hh hH hG
  have hS : 0 < h + D + k := by linarith
  have e1 := (i1Id_forms h D k).1
  simp only [sub_eq_add_neg _ (h * k), sub_eq_add_neg _ ((h + D) * (D + k)),
    sub_eq_add_neg _ (h * k * (2 * h + D))]
  have L {j : ℕ} (hj : j < 21) {M N : ℝ} := i1Id_lin_ne hu huL hj (M := M) (N := N)
  refine ⟨L (j := 3) (by norm_num) (by positivity) ?_, L (j := 6) (by norm_num) (by positivity) ?_,
    L (j := 12) (by norm_num) (by positivity) ?_, L (j := 19) (by norm_num) (by positivity) ?_,
    L (j := 18) (by norm_num) (by positivity) ?_, L (j := 11) (by norm_num) (by positivity) ?_,
    L (j := 16) (by norm_num) (by positivity) ?_, L (j := 10) (by norm_num) (by positivity) ?_,
    ?_, fun e => ?_⟩
  · simp only [i1IdKer]; field_simp
  · simp only [i1IdKer]; field_simp
  · simp only [i1IdKer]; field_simp
  · simp only [i1IdKer]; field_simp
  · simp only [i1IdKer]; field_simp
  · simp only [i1IdKer, e1]; field_simp
  · simp only [i1IdKer, e1]; field_simp
  · simp only [i1IdKer]; field_simp
  · simpa [i1IdKer, sub_eq_add_neg] using i1Id_add_ne hu huL (j := 13) (by norm_num)
  · refine L (j := 8) (by norm_num) (M := k * (D + k)) (N := -(h * (h + D))) (by positivity) ?_
      (by linarith)
    simp only [i1IdKer]; field_simp

end QED.ThreeLoopE

end
