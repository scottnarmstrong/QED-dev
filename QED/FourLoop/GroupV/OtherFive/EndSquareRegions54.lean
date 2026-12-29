/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndSquareCerts7

/-!
# Checks of the regions of the functions of the other five sets with a squared numerator, part 54

The kernel evaluates the check of each region in a theorem of its own, so that it needs less memory.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- The check of the region 5 of the certificate `squareCert835`. -/
theorem squareRegion835x5_ok : squareBndRegion squareCert835 squareRegion835x5
    8316576585435378 = true := by
  decide +kernel

/-- The check of the region 6 of the certificate `squareCert835`. -/
theorem squareRegion835x6_ok : squareBndRegion squareCert835 squareRegion835x6
    743238296193461 = true := by
  decide +kernel

/-- The check of the region 7 of the certificate `squareCert835`. -/
theorem squareRegion835x7_ok : squareBndRegion squareCert835 squareRegion835x7
    6152814279795195 = true := by
  decide +kernel

/-- The check of the region 8 of the certificate `squareCert835`. -/
theorem squareRegion835x8_ok : squareBndRegion squareCert835 squareRegion835x8
    1133218690443268 = true := by
  decide +kernel

/-- The check of the region 9 of the certificate `squareCert835`. -/
theorem squareRegion835x9_ok : squareBndRegion squareCert835 squareRegion835x9
    19632978354676867 = true := by
  decide +kernel

/-- The check of the region 10 of the certificate `squareCert835`. -/
theorem squareRegion835x10_ok : squareBndRegion squareCert835 squareRegion835x10
    194270266128974 = true := by
  decide +kernel

/-- The check of the region 11 of the certificate `squareCert835`. -/
theorem squareRegion835x11_ok : squareBndRegion squareCert835 squareRegion835x11
    1063891287686961 = true := by
  decide +kernel

/-- The check of the region 12 of the certificate `squareCert835`. -/
theorem squareRegion835x12_ok : squareBndRegion squareCert835 squareRegion835x12
    8587285471126264 = true := by
  decide +kernel

/-- The check of the region 13 of the certificate `squareCert835`. -/
theorem squareRegion835x13_ok : squareBndRegion squareCert835 squareRegion835x13
    548424282923904 = true := by
  decide +kernel

/-- The check of the region 14 of the certificate `squareCert835`. -/
theorem squareRegion835x14_ok : squareBndRegion squareCert835 squareRegion835x14
    55067296584457 = true := by
  decide +kernel

/-- The check of the region 15 of the certificate `squareCert835`. -/
theorem squareRegion835x15_ok : squareBndRegion squareCert835 squareRegion835x15
    1218105244352916 = true := by
  decide +kernel

/-- The check of the region 16 of the certificate `squareCert835`. -/
theorem squareRegion835x16_ok : squareBndRegion squareCert835 squareRegion835x16
    25636505162193334924 = true := by
  decide +kernel

end QED.FourLoop.GroupV.OtherFive
