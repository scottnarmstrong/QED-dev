/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.RowBelow.System
public import QED.FourLoop.GroupV.SetThree.RowBelow.Polynomials04
public import QED.FourLoop.GroupV.Rows.LegParts

/-!
# The leg 4 of the row for `0 < t < 1`: a part of the test of the block 1

The kernel computes the residual of the row exactly, for the columns of the system from 0 to 287,
and compares it with the stored bound. Several short tests take less time than a long one.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.RowBelow

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows

noncomputable section

/-- The residual of the block 1: the columns from 0 to 178. -/
theorem residual4_1_0 :
    finPart ((system.all.drop 0).take 179) block4_1.L 0 = true := by
  decide +kernel

/-- The residual of the block 1: the columns from 179 to 246. -/
theorem residual4_1_1 :
    finPart ((system.all.drop 179).take 68) block4_1.L 179 = true := by
  decide +kernel

/-- The residual of the block 1: the columns from 247 to 287. -/
theorem residual4_1_2 :
    finPart ((system.all.drop 247).take 41) block4_1.L 247 = true := by
  decide +kernel

end

end QED.FourLoop.GroupV.SetThree.RowBelow
