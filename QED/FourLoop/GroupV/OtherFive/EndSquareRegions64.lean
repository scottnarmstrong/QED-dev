/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndSquareCerts8

/-!
# Checks of the regions of the functions of the other five sets with a squared numerator, part 64

The kernel evaluates the check of each region in a theorem of its own, so that it needs less memory.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- The check of the region 1 of the certificate `squareCert839`. -/
theorem squareRegion839x1_ok : squareBndRegion squareCert839 squareRegion839x1
    107110155682106096956 = true := by
  decide +kernel

end QED.FourLoop.GroupV.OtherFive
