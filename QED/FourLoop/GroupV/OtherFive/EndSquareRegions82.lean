/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndSquareCerts10

/-!
# Checks of the regions of the functions of the other five sets with a squared numerator, part 82

The kernel evaluates the check of each region in a theorem of its own, so that it needs less memory.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- The check of the region 5 of the certificate `squareCert841`. -/
theorem squareRegion841x5_ok : squareBndRegion squareCert841 squareRegion841x5
    307265379153232861 = true := by
  decide +kernel

/-- The check of the region 6 of the certificate `squareCert841`. -/
theorem squareRegion841x6_ok : squareBndRegion squareCert841 squareRegion841x6
    64650998692255 = true := by
  decide +kernel

/-- The check of the region 7 of the certificate `squareCert841`. -/
theorem squareRegion841x7_ok : squareBndRegion squareCert841 squareRegion841x7
    99563399470520712 = true := by
  decide +kernel

/-- The check of the region 8 of the certificate `squareCert841`. -/
theorem squareRegion841x8_ok : squareBndRegion squareCert841 squareRegion841x8
    15352733877802345 = true := by
  decide +kernel

end QED.FourLoop.GroupV.OtherFive
