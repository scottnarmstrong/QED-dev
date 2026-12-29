/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndSquareCerts10
public import QED.FourLoop.GroupV.OtherFive.EndSquareCerts11

/-!
# Checks of the regions of the functions of the other five sets with a squared numerator, part 87

The kernel evaluates the check of each region in a theorem of its own, so that it needs less memory.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- The check of the region 13 of the certificate `squareCert841`. -/
theorem squareRegion841x13_ok : squareBndRegion squareCert841 squareRegion841x13
    165124582028422468 = true := by
  decide +kernel

/-- The check of the region 14 of the certificate `squareCert841`. -/
theorem squareRegion841x14_ok : squareBndRegion squareCert841 squareRegion841x14
    88910564175471 = true := by
  decide +kernel

/-- The check of the region 15 of the certificate `squareCert841`. -/
theorem squareRegion841x15_ok : squareBndRegion squareCert841 squareRegion841x15
    42670319752080052 = true := by
  decide +kernel

/-- The check of the region 16 of the certificate `squareCert841`. -/
theorem squareRegion841x16_ok : squareBndRegion squareCert841 squareRegion841x16
    18737926217472368 = true := by
  decide +kernel

/-- The check of the region 1 of the certificate `squareCert842`. -/
theorem squareRegion842x1_ok : squareBndRegion squareCert842 squareRegion842x1
    21212106913673400834 = true := by
  decide +kernel

/-- The check of the region 2 of the certificate `squareCert842`. -/
theorem squareRegion842x2_ok : squareBndRegion squareCert842 squareRegion842x2
    3689112106795785 = true := by
  decide +kernel

/-- The check of the region 3 of the certificate `squareCert842`. -/
theorem squareRegion842x3_ok : squareBndRegion squareCert842 squareRegion842x3
    93394226076429686 = true := by
  decide +kernel

/-- The check of the region 4 of the certificate `squareCert842`. -/
theorem squareRegion842x4_ok : squareBndRegion squareCert842 squareRegion842x4
    382497428029579 = true := by
  decide +kernel

/-- The check of the region 5 of the certificate `squareCert842`. -/
theorem squareRegion842x5_ok : squareBndRegion squareCert842 squareRegion842x5
    148892114069926862 = true := by
  decide +kernel

/-- The check of the region 6 of the certificate `squareCert842`. -/
theorem squareRegion842x6_ok : squareBndRegion squareCert842 squareRegion842x6
    48129118482317 = true := by
  decide +kernel

/-- The check of the region 7 of the certificate `squareCert842`. -/
theorem squareRegion842x7_ok : squareBndRegion squareCert842 squareRegion842x7
    54070661587334040 = true := by
  decide +kernel

/-- The check of the region 8 of the certificate `squareCert842`. -/
theorem squareRegion842x8_ok : squareBndRegion squareCert842 squareRegion842x8
    290370630552926 = true := by
  decide +kernel

end QED.FourLoop.GroupV.OtherFive
