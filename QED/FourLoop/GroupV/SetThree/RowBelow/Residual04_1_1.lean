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

The kernel computes the residual of the row exactly, for the columns of the system from 288 to 353,
and compares it with the stored bound. Several short tests take less time than a long one.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.RowBelow

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows

noncomputable section

/-- The residual of the block 1: the columns from 288 to 317. -/
theorem residual4_1_3 :
    finPart ((system.all.drop 288).take 30) block4_1.L 288 = true := by
  decide +kernel

/-- The residual of the block 1: the columns from 318 to 335. -/
theorem residual4_1_4 :
    finPart ((system.all.drop 318).take 18) block4_1.L 318 = true := by
  decide +kernel

/-- The residual of the block 1: the columns from 336 to 353. -/
theorem residual4_1_5 :
    finPart ((system.all.drop 336).take 18) block4_1.L 336 = true := by
  decide +kernel

end

end QED.FourLoop.GroupV.SetThree.RowBelow
