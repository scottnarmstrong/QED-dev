/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.ReductionIdentity
import Mathlib.Tactic.IntervalCases

/-!
# The kernel check of the certificate for the rational rest

The identity has degree at most `7` in `y`. It is checked at the eight values `y = 1, 2, …, 128`,
each time by one evaluation at powers of two in the other four variables.
-/

public section

namespace QED.FourLoop.SetFourA.Num.Reduction

open Expr

/-- The exponents of the four coordinates in the test. -/
def restExps : List ℕ := [81, 702, 5147, 41932]

private theorem rest_vars : varsBelow 5 restId = true := by
  decide +kernel

private theorem rest_degree : (degY restId).ble 7 = true := by
  decide +kernel

private theorem rest_bounds : boundsY 7 restId restExps = true := by
  decide +kernel

private theorem rest_value0 : valueY 0 restId restExps = true := by
  decide +kernel

private theorem rest_value1 : valueY 1 restId restExps = true := by
  decide +kernel

private theorem rest_value2 : valueY 2 restId restExps = true := by
  decide +kernel

private theorem rest_value3 : valueY 3 restId restExps = true := by
  decide +kernel

private theorem rest_value4 : valueY 4 restId restExps = true := by
  decide +kernel

private theorem rest_value5 : valueY 5 restId restExps = true := by
  decide +kernel

private theorem rest_value6 : valueY 6 restId restExps = true := by
  decide +kernel

private theorem rest_value7 : valueY 7 restId restExps = true := by
  decide +kernel

/-- **The numerator is equal to the certificate.** -/
theorem rest_check (a b c x y : ℝ) : ev (point a b c x y) restId = 0 := by
  refine ev_zero_of_tests rfl 7 rest_vars rest_degree rest_bounds fun t ht => ?_
  interval_cases t
  exacts [rest_value0, rest_value1, rest_value2, rest_value3, rest_value4, rest_value5,
    rest_value6, rest_value7]

end QED.FourLoop.SetFourA.Num.Reduction

end
