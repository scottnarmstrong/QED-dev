/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowToRealLimit

/-!
# An interval for the end at infinity

The exact rational end in `Passage.RowToInfinity` is a special case.
Different functions can have independent certified radii. The price
for each one is its radius times the absolute value of its weight.
The sum is taken after collecting all occurrences of that function.
-/

open Finset QED.FourLoop.Passage

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

variable {n : ℕ}

/-- Weighted error for any number of endpoint values, ignoring those with zero weight. -/
theorem weighted_error {v : Fin n → ℝ} {w a r : Fin n → ℚ}
    (h : ∀ i, w i ≠ 0 → |v i - a i| ≤ r i) :
    |∑ i, (w i : ℝ) * v i - ((∑ i, w i * a i : ℚ) : ℝ)| ≤
      ((∑ i, |w i| * r i : ℚ) : ℝ) := by
  rw [Rat.cast_sum, Rat.cast_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_abs, ← mul_sub, abs_mul]
  by_cases hw : w i = 0
  · simp [hw]
  · exact mul_le_mul_of_nonneg_left (h i hw) (abs_nonneg _)

variable (e : Fin n → ℝ → ℝ) (m : Fin n → Fin n → ℝ → ℝ) (bad : Finset ℝ)
  (G : ℝ → Fin n → ℝ)

/-- The upper part of a verified transport with a single enclosure at infinity. -/
structure IntervalRow (r : RowFunctions (n := n)) extends RowToRealLimit e m bad G r where
  u : ℚ
  radius : ℚ
  value : |toRowToRealLimit.limit - u| ≤ radius

end QED.FourLoop.GroupV.OtherFive
