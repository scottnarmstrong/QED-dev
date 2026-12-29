/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndSquareCerts13

/-!
# Checks of the regions of the functions of the other five sets with a squared numerator, part 109

The kernel evaluates the check of each region in a theorem of its own, so that it needs less memory.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- The check of the region 12 of the certificate `squareCert844`. -/
theorem squareRegion844x12_ok : squareBndRegion squareCert844 squareRegion844x12
    3445110400540488 = true := by
  decide +kernel

/-- The check of the region 13 of the certificate `squareCert844`. -/
theorem squareRegion844x13_ok : squareBndRegion squareCert844 squareRegion844x13
    11219745701622354 = true := by
  decide +kernel

/-- The check of the region 14 of the certificate `squareCert844`. -/
theorem squareRegion844x14_ok : squareBndRegion squareCert844 squareRegion844x14
    1228456033651551 = true := by
  decide +kernel

/-- The check of the region 15 of the certificate `squareCert844`. -/
theorem squareRegion844x15_ok : squareBndRegion squareCert844 squareRegion844x15
    17252948711795327 = true := by
  decide +kernel

/-- The check of the region 16 of the certificate `squareCert844`. -/
theorem squareRegion844x16_ok : squareBndRegion squareCert844 squareRegion844x16
    3707085301252148 = true := by
  decide +kernel

end QED.FourLoop.GroupV.OtherFive
