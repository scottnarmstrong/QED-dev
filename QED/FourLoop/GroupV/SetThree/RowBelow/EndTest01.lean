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
# The test of the row for `0 < t < 1` at `t = 0`, part 1

The kernel tests the first coefficients of the polynomials of the block 0 of the leg 0, for some
of the functions in each theorem (`finEndPart`). `QED.FourLoop.GroupV.SetThree.RowBelow.AtZero`
uses the tests.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.RowBelow

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows

/-- The test of the block 0 for the functions from 294 to 308. -/
theorem atZeroPart0_294 : finEndPart block0_0 system.all leadSum atZero0 further.used
    functionExponents.get 16 limits.get limitWeights.get 0 42 7 294 15 = true := by decide +kernel

/-- The test of the block 0 for the functions from 309 to 323. -/
theorem atZeroPart0_309 : finEndPart block0_0 system.all leadSum atZero0 further.used
    functionExponents.get 16 limits.get limitWeights.get 0 42 7 309 15 = true := by decide +kernel

/-- The test of the block 0 for the functions from 324 to 338. -/
theorem atZeroPart0_324 : finEndPart block0_0 system.all leadSum atZero0 further.used
    functionExponents.get 16 limits.get limitWeights.get 0 42 7 324 15 = true := by decide +kernel

/-- The test of the block 0 for the functions from 339 to 353. -/
theorem atZeroPart0_339 : finEndPart block0_0 system.all leadSum atZero0 further.used
    functionExponents.get 16 limits.get limitWeights.get 0 42 7 339 15 = true := by decide +kernel

end QED.FourLoop.GroupV.SetThree.RowBelow
