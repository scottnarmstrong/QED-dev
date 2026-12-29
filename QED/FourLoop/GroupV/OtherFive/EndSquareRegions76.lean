/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndSquareCerts8

/-!
# Checks of the regions of the functions of the other five sets with a squared numerator, part 76

The kernel evaluates the check of each region in a theorem of its own, so that it needs less memory.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- The check of the region 13 of the certificate `squareCert839`. -/
theorem squareRegion839x13_ok : squareBndRegion squareCert839 squareRegion839x13
    2479850538443704 = true := by
  decide +kernel

/-- The check of the region 14 of the certificate `squareCert839`. -/
theorem squareRegion839x14_ok : squareBndRegion squareCert839 squareRegion839x14
    142477625486689 = true := by
  decide +kernel

/-- The check of the region 15 of the certificate `squareCert839`. -/
theorem squareRegion839x15_ok : squareBndRegion squareCert839 squareRegion839x15
    20555525913128050 = true := by
  decide +kernel

/-- The check of the region 16 of the certificate `squareCert839`. -/
theorem squareRegion839x16_ok : squareBndRegion squareCert839 squareRegion839x16
    215936292838424238 = true := by
  decide +kernel

end QED.FourLoop.GroupV.OtherFive
