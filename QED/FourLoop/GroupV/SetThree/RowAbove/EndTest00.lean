/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Rows.EndTest
public import QED.FourLoop.GroupV.SetThree.RowAbove.Leg06
public import QED.FourLoop.GroupV.SetThree.RowAbove.EndNumbers
public import QED.FourLoop.GroupV.SetThree.RowAbove.DerivativeData

/-!
# The test of the row for `t > 1` at the infinite end, part 0

The kernel tests the first coefficients of the polynomials of the block 0 of the leg 6, for some
of the functions in each theorem (`farEndPart`).
`QED.FourLoop.GroupV.SetThree.RowAbove.AtInfinity` uses the tests.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.RowAbove

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows

/-- The test of the block 0 for the functions from 0 to 141. -/
theorem atInfinityPart0_0 : farEndPart block6_0 system.all leadSum atInfinity further.used
    functionExponents.get 16 limits.get limitWeights.get 0 14 19 0 142 = true := by decide +kernel

end QED.FourLoop.GroupV.SetThree.RowAbove
