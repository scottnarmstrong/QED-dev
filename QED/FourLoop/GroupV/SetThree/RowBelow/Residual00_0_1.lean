/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.RowBelow.System
public import QED.FourLoop.GroupV.SetThree.RowBelow.Polynomials00
public import QED.FourLoop.GroupV.Rows.LegParts

/-!
# The leg 0 of the row for `0 < t < 1`: a part of the test of the block 0

The kernel computes the residual of the row exactly, for the columns of the system from 151 to 213,
and compares it with the stored bound.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.RowBelow

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows

noncomputable section

/-- The residual of the block 0: the columns from 151 to 213. -/
theorem residual0_0_1 :
    finPart ((system.all.drop 151).take 63) block0_0.L 151 = true := by
  decide +kernel

end

end QED.FourLoop.GroupV.SetThree.RowBelow
