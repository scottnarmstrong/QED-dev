/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndSquareCerts9

/-!
# Checks of the regions of the functions of the other five sets with a squared numerator, part 77

The kernel evaluates the check of each region in a theorem of its own, so that it needs less memory.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- The check of the region 1 of the certificate `squareCert840`. -/
theorem squareRegion840x1_ok : squareBndRegion squareCert840 squareRegion840x1
    19971215903372435546 = true := by
  decide +kernel

/-- The check of the region 2 of the certificate `squareCert840`. -/
theorem squareRegion840x2_ok : squareBndRegion squareCert840 squareRegion840x2
    3831588692937529 = true := by
  decide +kernel

/-- The check of the region 3 of the certificate `squareCert840`. -/
theorem squareRegion840x3_ok : squareBndRegion squareCert840 squareRegion840x3
    96693417031701485 = true := by
  decide +kernel

/-- The check of the region 4 of the certificate `squareCert840`. -/
theorem squareRegion840x4_ok : squareBndRegion squareCert840 squareRegion840x4
    444954280488877 = true := by
  decide +kernel

/-- The check of the region 5 of the certificate `squareCert840`. -/
theorem squareRegion840x5_ok : squareBndRegion squareCert840 squareRegion840x5
    148738184244551789 = true := by
  decide +kernel

/-- The check of the region 6 of the certificate `squareCert840`. -/
theorem squareRegion840x6_ok : squareBndRegion squareCert840 squareRegion840x6
    77302348089713 = true := by
  decide +kernel

/-- The check of the region 7 of the certificate `squareCert840`. -/
theorem squareRegion840x7_ok : squareBndRegion squareCert840 squareRegion840x7
    54128667942866704 = true := by
  decide +kernel

/-- The check of the region 8 of the certificate `squareCert840`. -/
theorem squareRegion840x8_ok : squareBndRegion squareCert840 squareRegion840x8
    239910522206417 = true := by
  decide +kernel

/-- The check of the region 9 of the certificate `squareCert840`. -/
theorem squareRegion840x9_ok : squareBndRegion squareCert840 squareRegion840x9
    692712922920731370 = true := by
  decide +kernel

/-- The check of the region 10 of the certificate `squareCert840`. -/
theorem squareRegion840x10_ok : squareBndRegion squareCert840 squareRegion840x10
    448720380961302 = true := by
  decide +kernel

/-- The check of the region 11 of the certificate `squareCert840`. -/
theorem squareRegion840x11_ok : squareBndRegion squareCert840 squareRegion840x11
    19922441064155815 = true := by
  decide +kernel

/-- The check of the region 12 of the certificate `squareCert840`. -/
theorem squareRegion840x12_ok : squareBndRegion squareCert840 squareRegion840x12
    178304511160139 = true := by
  decide +kernel

/-- The check of the region 13 of the certificate `squareCert840`. -/
theorem squareRegion840x13_ok : squareBndRegion squareCert840 squareRegion840x13
    92196242559927503 = true := by
  decide +kernel

/-- The check of the region 14 of the certificate `squareCert840`. -/
theorem squareRegion840x14_ok : squareBndRegion squareCert840 squareRegion840x14
    75414828341223 = true := by
  decide +kernel

/-- The check of the region 15 of the certificate `squareCert840`. -/
theorem squareRegion840x15_ok : squareBndRegion squareCert840 squareRegion840x15
    14408222299266524 = true := by
  decide +kernel

/-- The check of the region 16 of the certificate `squareCert840`. -/
theorem squareRegion840x16_ok : squareBndRegion squareCert840 squareRegion840x16
    1365035544081877 = true := by
  decide +kernel

end QED.FourLoop.GroupV.OtherFive
