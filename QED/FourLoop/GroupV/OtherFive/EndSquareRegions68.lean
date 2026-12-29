/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndSquareCerts8

/-!
# Checks of the regions of the functions of the other five sets with a squared numerator, part 68

The kernel evaluates the check of each region in a theorem of its own, so that it needs less memory.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- The check of the region 5 of the certificate `squareCert839`. -/
theorem squareRegion839x5_ok : squareBndRegion squareCert839 squareRegion839x5
    6064698428792728 = true := by
  decide +kernel

end QED.FourLoop.GroupV.OtherFive
