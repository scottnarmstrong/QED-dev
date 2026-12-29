/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.RowBelow.DerivativeData
public import QED.FourLoop.GroupV.SetThree.RowBelow.System

/-!
# The derivatives of the functions of the path, for `0 < t < 1`: steps of the group 1

The test of a group of steps (`derivativeRows`). The value of a test is computed by reduction in the
kernel.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.RowBelow

/-- The 35 steps of the group 1. -/
theorem group1_test : (derivativeRows.group 1).test system.all 354 = true := by
  decide +kernel

end QED.FourLoop.GroupV.SetThree.RowBelow
