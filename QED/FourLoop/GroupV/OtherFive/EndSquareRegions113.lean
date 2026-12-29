/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndSquareCerts14

/-!
# Checks of the regions of the functions of the other five sets with a squared numerator, part 113

The kernel evaluates the check of each region in a theorem of its own, so that it needs less memory.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- The check of the region 4 of the certificate `squareCert845`. -/
theorem squareRegion845x4_ok : squareBndRegion squareCert845 squareRegion845x4
    2890793051829637 = true := by
  decide +kernel

/-- The check of the region 5 of the certificate `squareCert845`. -/
theorem squareRegion845x5_ok : squareBndRegion squareCert845 squareRegion845x5
    55881581934487690 = true := by
  decide +kernel

/-- The check of the region 6 of the certificate `squareCert845`. -/
theorem squareRegion845x6_ok : squareBndRegion squareCert845 squareRegion845x6
    4843368967649695 = true := by
  decide +kernel

/-- The check of the region 7 of the certificate `squareCert845`. -/
theorem squareRegion845x7_ok : squareBndRegion squareCert845 squareRegion845x7
    2031103219559404 = true := by
  decide +kernel

/-- The check of the region 8 of the certificate `squareCert845`. -/
theorem squareRegion845x8_ok : squareBndRegion squareCert845 squareRegion845x8
    8650716574400699 = true := by
  decide +kernel

/-- The check of the region 9 of the certificate `squareCert845`. -/
theorem squareRegion845x9_ok : squareBndRegion squareCert845 squareRegion845x9
    1847488206480325216 = true := by
  decide +kernel

/-- The check of the region 10 of the certificate `squareCert845`. -/
theorem squareRegion845x10_ok : squareBndRegion squareCert845 squareRegion845x10
    71409990875049395 = true := by
  decide +kernel

/-- The check of the region 11 of the certificate `squareCert845`. -/
theorem squareRegion845x11_ok : squareBndRegion squareCert845 squareRegion845x11
    4603065293033759 = true := by
  decide +kernel

/-- The check of the region 12 of the certificate `squareCert845`. -/
theorem squareRegion845x12_ok : squareBndRegion squareCert845 squareRegion845x12
    4546199153465899 = true := by
  decide +kernel

end QED.FourLoop.GroupV.OtherFive
