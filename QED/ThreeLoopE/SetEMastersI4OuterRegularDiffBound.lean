/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterRegularCompare

/-!
# Set (e), master I₄: a uniform bound for regular path replacement

For words of fixed length, an upper bound for the kernel integrals
and an upper bound for the integrated kernel error control every
word difference on the segment.
-/

@[expose] public section

open Set Real MeasureTheory

namespace QED.ThreeLoopE

variable {α : Type*}

theorem i4_outer_regular_bound_le_power {K : α → ℝ → ℝ} {c d M : ℝ} (hcd : c ≤ d)
    (hM : 0 ≤ M) (hK : ∀ a, (∫ t in c..d, |K a t|) ≤ M) (w : List α) :
    i4OuterRegularBound K c d w ≤ M ^ w.length := by
  induction w with
  | nil => exact le_rfl
  | cons a w ih =>
    rw [i4OuterRegularBound, List.length_cons, pow_succ']
    exact mul_le_mul (hK a) ih (i4_outer_regular_bound_nonneg K hcd w) hM

/-- The factor on the error for replacing one kernel at each position. -/
def i4OuterRegularErrorFactor (M : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => M ^ n + M * i4OuterRegularErrorFactor M n

private theorem i4_outer_regular_error_factor_nonneg {M : ℝ} (hM : 0 ≤ M) (n : ℕ) :
    0 ≤ i4OuterRegularErrorFactor M n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact add_nonneg (pow_nonneg hM _) (mul_nonneg hM ih)

theorem i4_outer_regular_difference_le_error {K L : α → ℝ → ℝ} {c d M E : ℝ}
    (hcd : c ≤ d) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hK : ∀ a, (∫ t in c..d, |K a t|) ≤ M) (hL : ∀ a, (∫ t in c..d, |L a t|) ≤ M)
    (hKL : ∀ a, (∫ t in c..d, |K a t - L a t|) ≤ E) (w : List α) :
    i4OuterRegularDifference K L c d w ≤ E * i4OuterRegularErrorFactor M w.length := by
  induction w with
  | nil => simp [i4OuterRegularDifference, i4OuterRegularErrorFactor]
  | cons a w ih =>
    rw [i4OuterRegularDifference, List.length_cons, i4OuterRegularErrorFactor]
    calc
      _ ≤ E * M ^ w.length + M * (E * i4OuterRegularErrorFactor M w.length) := by
        apply add_le_add
        · exact mul_le_mul (hKL a) (i4_outer_regular_bound_le_power hcd hM hK w)
            (i4_outer_regular_bound_nonneg K hcd w) hE
        · have hL₀ : 0 ≤ ∫ t in c..d, |L a t| :=
            intervalIntegral.integral_nonneg hcd fun _ _ => abs_nonneg _
          exact (mul_le_mul_of_nonneg_left ih hL₀).trans (mul_le_mul_of_nonneg_right
            (hL a) (mul_nonneg hE (i4_outer_regular_error_factor_nonneg hM _)))
      _ = _ := by ring

theorem i4_outer_regular_error_factor_eq {M : ℝ} (n : ℕ) :
    i4OuterRegularErrorFactor M (n + 1) = (n + 1 : ℝ) * M ^ n := by
  induction n with
  | zero => simp [i4OuterRegularErrorFactor]
  | succ n ih =>
    rw [i4OuterRegularErrorFactor, ih, pow_succ', Nat.cast_succ]
    ring

end QED.ThreeLoopE

end
