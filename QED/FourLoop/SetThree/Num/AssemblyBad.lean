/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Assembly

/-!
# The excluded points

`badSet` contains the points `T > 0` that are excluded in the identities: at these points a
denominator of a certificate vanishes for `d = 4`.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num

/-- **The excluded points**: the zeros `T > 0` at `d = 4` of the denominators of the system and of
the certificates. -/
noncomputable def badSet : Finset ℝ :=
  {1, 2, 3, 4, 6, 16, 2 / 5, 4 / 5, 4 / 3, 7 / 4, 10 / 3, √7 - 1, (3 + √57) / 4}

theorem ne_bad {T c : ℝ} (h : T ∉ badSet) (hc : c ∈ badSet) : T ≠ c := fun e => h (e ▸ hc)

theorem quad_g2 {T : ℝ} (h0 : 0 < T) (h : T ∉ badSet) : T ^ 2 + 2 * T - 6 ≠ 0 := fun e => by
  have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num)
  have h2 : (T - (√7 - 1)) * (T + √7 + 1) = 0 := by linear_combination e + h1 * (-1)
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact ne_bad h (c := √7 - 1) (by simp [badSet]) (sub_eq_zero.1 h3)
  · linarith [Real.sqrt_nonneg 7]

theorem quad_b0 {T : ℝ} (h0 : 0 < T) (h : T ∉ badSet) : 2 * T ^ 2 - 3 * T - 6 ≠ 0 := fun e => by
  have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 57 by norm_num)
  have h2 : (T - (3 + √57) / 4) * (4 * T - 3 + √57) = 0 := by
    linear_combination 2 * e - h1 / 4
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact ne_bad h (c := (3 + √57) / 4) (by simp [badSet]) (sub_eq_zero.1 h3)
  · have h4 : (3 : ℝ) < √57 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith

end QED.FourLoop.SetThree.Num

end
