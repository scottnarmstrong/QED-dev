/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndSquareCerts13

/-!
# Checks of the regions of the functions of the other five sets with a squared numerator, part 105

The kernel evaluates the check of each region in a theorem of its own, so that it needs less memory.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- The check of the region 4 of the certificate `squareCert844`. -/
theorem squareRegion844x4_ok : squareBndRegion squareCert844 squareRegion844x4
    2890793051829637 = true := by
  decide +kernel

/-- The check of the region 5 of the certificate `squareCert844`. -/
theorem squareRegion844x5_ok : squareBndRegion squareCert844 squareRegion844x5
    52601414008213682 = true := by
  decide +kernel

/-- The check of the region 6 of the certificate `squareCert844`. -/
theorem squareRegion844x6_ok : squareBndRegion squareCert844 squareRegion844x6
    4656693028783507 = true := by
  decide +kernel

/-- The check of the region 7 of the certificate `squareCert844`. -/
theorem squareRegion844x7_ok : squareBndRegion squareCert844 squareRegion844x7
    1308387376533554 = true := by
  decide +kernel

/-- The check of the region 8 of the certificate `squareCert844`. -/
theorem squareRegion844x8_ok : squareBndRegion squareCert844 squareRegion844x8
    8786914052977572 = true := by
  decide +kernel

end QED.FourLoop.GroupV.OtherFive
