/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.ReductionValueAngle
import Mathlib.Tactic.IntervalCases

/-!
# The kernel check of the certificate for the angle terms

The identity has degree at most `7` in `y`. It is checked at the eight values `y = 1, 2, …, 128`,
each time by one evaluation at powers of two in the other four variables.
-/

public section

namespace QED.FourLoop.SetFourA.Num.Reduction

open Expr

private theorem angle_vars : varsBelow 5 angleId = true := by
  decide +kernel

private theorem angle_degree : (degY angleId).ble 7 = true := by
  decide +kernel

private theorem angle_bounds : boundsY 7 angleId angleExps = true := by
  decide +kernel

private theorem angle_value4 : valueY 4 angleId angleExps = true := by
  decide +kernel

private theorem angle_value5 : valueY 5 angleId angleExps = true := by
  decide +kernel

private theorem angle_value6 : valueY 6 angleId angleExps = true := by
  decide +kernel

private theorem angle_value7 : valueY 7 angleId angleExps = true := by
  decide +kernel

/-- **The numerator is equal to the certificate.** -/
theorem angle_check (a b c x y : ℝ) : ev (point a b c x y) angleId = 0 := by
  refine ev_zero_of_tests rfl 7 angle_vars angle_degree angle_bounds fun t ht => ?_
  interval_cases t
  exacts [angle_value0, angle_value1, angle_value2, angle_value3, angle_value4, angle_value5,
    angle_value6, angle_value7]

end QED.FourLoop.SetFourA.Num.Reduction

end
