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
# The test of the row for `0 < t < 1` at `t = 0`, part 2

The kernel tests the first coefficients of the polynomials of the block 1 of the leg 0, for some
of the functions in each theorem (`finEndPart`). `QED.FourLoop.GroupV.SetThree.RowBelow.AtZero`
uses the tests.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.RowBelow

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows

/-- The test of the block 1 for the functions from 0 to 279. -/
theorem atZeroPart1_0 : finEndPart block0_1 system.all leadSum atZero1 further.used
    functionExponents.get 16 limits.get (fun _ => 0) 0 42 5 0 280 = true := by decide +kernel

/-- The test of the block 1 for the functions from 280 to 353. -/
theorem atZeroPart1_280 : finEndPart block0_1 system.all leadSum atZero1 further.used
    functionExponents.get 16 limits.get (fun _ => 0) 0 42 5 280 74 = true := by decide +kernel

end QED.FourLoop.GroupV.SetThree.RowBelow
