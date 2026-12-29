/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.RowAbove.ChangeData
public import QED.FourLoop.GroupV.SetThree.RowAbove.System
public import QED.FourLoop.GroupV.SetThree.PathSystem

/-!
# The change to the functions of the row for `t > 1`: first tests

The tests of the systems, of the matrix and of the first block of rows (`changeData`). The value of
a test is computed by reduction in the kernel.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.RowAbove

/-- The tests that belong to no block. -/
theorem change_test : changeData.globalTest system.all pathSystem.all functionMatrix
    functionMatrix.columns functionMatrix.tree.get functionMatrix.columns.tree.get 142 358 =
      true := by
  decide +kernel

/-- The 142 rows of the block 0. -/
theorem block0_test :
    block0.test system.tree.get pathSystem.all denominators 142 358 = true := by
  decide +kernel

end QED.FourLoop.GroupV.SetThree.RowAbove
