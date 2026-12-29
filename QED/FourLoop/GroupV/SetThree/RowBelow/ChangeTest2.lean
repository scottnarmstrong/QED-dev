/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.RowBelow.ChangeData
public import QED.FourLoop.GroupV.SetThree.RowBelow.System
public import QED.FourLoop.GroupV.SetThree.PathSystem

/-!
# The change to the functions of the row for `0 < t < 1`: rows of the block 2

The test of a block of rows (`changeData`). The value of a test is computed by reduction in the
kernel.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.RowBelow

/-- The 48 rows of the block 2. -/
theorem block2_test :
    block2.test system.tree.get pathSystem.all denominators 354 358 = true := by
  decide +kernel

end QED.FourLoop.GroupV.SetThree.RowBelow
