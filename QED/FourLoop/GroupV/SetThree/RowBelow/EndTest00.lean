/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Rows.EndTest
public import QED.FourLoop.GroupV.SetThree.RowBelow.Leg00
public import QED.FourLoop.GroupV.SetThree.RowBelow.EndNumbers
public import QED.FourLoop.GroupV.SetThree.RowBelow.DerivativeData

/-!
# The test of the row for `0 < t < 1` at `t = 0`, part 0

The kernel tests the first coefficients of the polynomials of the block 0 of the leg 0, for some
of the functions in each theorem (`finEndPart`). `QED.FourLoop.GroupV.SetThree.RowBelow.AtZero`
uses the tests.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.RowBelow

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows

/-- The test of the block 0 for the functions from 0 to 159. -/
theorem atZeroPart0_0 : finEndPart block0_0 system.all leadSum atZero0 further.used
    functionExponents.get 16 limits.get limitWeights.get 0 42 7 0 160 = true := by decide +kernel

/-- The test of the block 0 for the functions from 160 to 219. -/
theorem atZeroPart0_160 : finEndPart block0_0 system.all leadSum atZero0 further.used
    functionExponents.get 16 limits.get limitWeights.get 0 42 7 160 60 = true := by decide +kernel

/-- The test of the block 0 for the functions from 220 to 259. -/
theorem atZeroPart0_220 : finEndPart block0_0 system.all leadSum atZero0 further.used
    functionExponents.get 16 limits.get limitWeights.get 0 42 7 220 40 = true := by decide +kernel

/-- The test of the block 0 for the functions from 260 to 293. -/
theorem atZeroPart0_260 : finEndPart block0_0 system.all leadSum atZero0 further.used
    functionExponents.get 16 limits.get limitWeights.get 0 42 7 260 34 = true := by decide +kernel

end QED.FourLoop.GroupV.SetThree.RowBelow
