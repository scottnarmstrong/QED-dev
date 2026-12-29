/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndSquareCerts11

/-!
# Checks of the regions of the functions of the other five sets with a squared numerator, part 88

The kernel evaluates the check of each region in a theorem of its own, so that it needs less memory.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- The check of the region 9 of the certificate `squareCert842`. -/
theorem squareRegion842x9_ok : squareBndRegion squareCert842 squareRegion842x9
    684772210083456690 = true := by
  decide +kernel

/-- The check of the region 10 of the certificate `squareCert842`. -/
theorem squareRegion842x10_ok : squareBndRegion squareCert842 squareRegion842x10
    448720380961302 = true := by
  decide +kernel

/-- The check of the region 11 of the certificate `squareCert842`. -/
theorem squareRegion842x11_ok : squareBndRegion squareCert842 squareRegion842x11
    19832869511533443 = true := by
  decide +kernel

/-- The check of the region 12 of the certificate `squareCert842`. -/
theorem squareRegion842x12_ok : squareBndRegion squareCert842 squareRegion842x12
    273825296098825 = true := by
  decide +kernel

/-- The check of the region 13 of the certificate `squareCert842`. -/
theorem squareRegion842x13_ok : squareBndRegion squareCert842 squareRegion842x13
    92063896833035355 = true := by
  decide +kernel

/-- The check of the region 14 of the certificate `squareCert842`. -/
theorem squareRegion842x14_ok : squareBndRegion squareCert842 squareRegion842x14
    75254764391511 = true := by
  decide +kernel

/-- The check of the region 15 of the certificate `squareCert842`. -/
theorem squareRegion842x15_ok : squareBndRegion squareCert842 squareRegion842x15
    14359748230246044 = true := by
  decide +kernel

/-- The check of the region 16 of the certificate `squareCert842`. -/
theorem squareRegion842x16_ok : squareBndRegion squareCert842 squareRegion842x16
    1409051757618799 = true := by
  decide +kernel

end QED.FourLoop.GroupV.OtherFive
