/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.RowBelow.DerivativeData
public import QED.FourLoop.GroupV.SetThree.RowBelow.System
public import QED.FourLoop.GroupV.SetThree.RowBelow.FunctionMatrix

/-!
# The derivatives of the functions of the path, for `0 < t < 1`: first tests

The tests of the numbers, of the rows of the order `0` and of the first group of steps
(`derivativeRows`). The value of a test is computed by reduction in the kernel.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.RowBelow

/-- The system of the row has 354 functions, and the numbers in its columns increase. -/
theorem system_test : Rows.systemTest system.all 354 = true := by
  decide +kernel

/-- Each row of the order `k > 0` is the end of a step from a row of the order `k - 1`. -/
theorem numbers_test : derivativeRows.numbersTest 358 = true := by
  decide +kernel

/-- The rows of the order `0`. -/
theorem bases_test : derivativeRows.basesTest functionMatrix.tree.get 354 = true := by
  decide +kernel

/-- The 150 steps of the group 0. -/
theorem group0_test : (derivativeRows.group 0).test system.all 354 = true := by
  decide +kernel

end QED.FourLoop.GroupV.SetThree.RowBelow
