/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.ReductionValueRoot
import Mathlib.Tactic.IntervalCases

/-!
# The kernel check of the certificate for the roots

The identity has degree at most `7` in `y`. It is checked at the eight values `y = 1, 2, …, 128`,
each time by one evaluation at powers of two in the other four variables.
-/

public section

namespace QED.FourLoop.SetFourA.Num.Reduction

open Expr

private theorem root_vars : varsBelow 5 rootId = true := by
  decide +kernel

private theorem root_degree : (degY rootId).ble 7 = true := by
  decide +kernel

private theorem root_bounds : boundsY 7 rootId rootExps = true := by
  decide +kernel

private theorem root_value4 : valueY 4 rootId rootExps = true := by
  decide +kernel

private theorem root_value5 : valueY 5 rootId rootExps = true := by
  decide +kernel

private theorem root_value6 : valueY 6 rootId rootExps = true := by
  decide +kernel

private theorem root_value7 : valueY 7 rootId rootExps = true := by
  decide +kernel

/-- **The numerator is equal to the certificate.** -/
theorem root_check (a b c x y : ℝ) : ev (point a b c x y) rootId = 0 := by
  refine ev_zero_of_tests rfl 7 root_vars root_degree root_bounds fun t ht => ?_
  interval_cases t
  exacts [root_value0, root_value1, root_value2, root_value3, root_value4, root_value5,
    root_value6, root_value7]

end QED.FourLoop.SetFourA.Num.Reduction

end
