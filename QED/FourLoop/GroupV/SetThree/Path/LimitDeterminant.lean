/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.LimitRowInverse
public import QED.FourLoop.GroupV.SetThree.Path.LimitInverse
public import QED.FourLoop.GroupV.SetThree.Path.Limits

/-!
# The limits of the pivot rows of set 3 are independent

The rows `0, …, 437` of the table `Limits.rows` are a square matrix of polynomials. The kernel
multiplies its values at `z = 8` with the stored inverse modulo 31. So the determinant is not zero.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.Path.Limits

open QED.Algebra.RatCert QED.Algebra.RatCert.Replay

private theorem check_rows_0 : checkLimitRows inverseSizes inverseRow (nat_lit 8)
    (fun i => (rows i).Y) (nat_lit 0) (nat_lit 110) = true := by decide +kernel

private theorem check_rows_110 : checkLimitRows inverseSizes inverseRow (nat_lit 8)
    (fun i => (rows i).Y) (nat_lit 110) (nat_lit 109) = true := by decide +kernel

private theorem check_rows_219 : checkLimitRows inverseSizes inverseRow (nat_lit 8)
    (fun i => (rows i).Y) (nat_lit 219) (nat_lit 110) = true := by decide +kernel

private theorem check_rows_329 : checkLimitRows inverseSizes inverseRow (nat_lit 8)
    (fun i => (rows i).Y) (nat_lit 329) (nat_lit 109) = true := by decide +kernel

/-- **The determinant of the limits of the pivot rows is not zero.** -/
theorem det_ne_zero :
    (Matrix.of fun i k : Fin 438 => (rows i).Y.numerator k).det ≠ 0 := by
  refine det_numerator_ne_zero (c := inverseSizes) (r := fun i => (rows i).Y) (z₀ := 8)
    checkInverseSizes_eq (by decide) checkInverseLanes_eq fun i (hi : i < 438) => ?_
  rcases Nat.lt_or_ge i 110 with h | h1
  · exact checkLimitRow_of_rows check_rows_0 i i.zero_le h
  rcases Nat.lt_or_ge i 219 with h | h2
  · exact checkLimitRow_of_rows check_rows_110 i h1 h
  rcases Nat.lt_or_ge i 329 with h | h3
  · exact checkLimitRow_of_rows check_rows_219 i h2 h
  exact checkLimitRow_of_rows check_rows_329 i h3 hi

end QED.FourLoop.GroupV.SetThree.Path.Limits

end
