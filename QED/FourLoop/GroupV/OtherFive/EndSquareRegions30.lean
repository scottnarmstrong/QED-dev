/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndSquareCerts2
public import QED.FourLoop.GroupV.OtherFive.EndSquareCerts3

/-!
# Checks of the regions of the functions of the other five sets with a squared numerator, part 30

The kernel evaluates the check of each region in a theorem of its own, so that it needs less memory.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- The check of the region 15 of the certificate `squareCert826`. -/
theorem squareRegion826x15_ok : squareBndRegion squareCert826 squareRegion826x15
    1472924629787224 = true := by
  decide +kernel

/-- The check of the region 16 of the certificate `squareCert826`. -/
theorem squareRegion826x16_ok : squareBndRegion squareCert826 squareRegion826x16
    16564345687981174 = true := by
  decide +kernel

/-- The check of the region 1 of the certificate `squareCert829`. -/
theorem squareRegion829x1_ok : squareBndRegion squareCert829 squareRegion829x1
    111345049235894320558 = true := by
  decide +kernel

/-- The check of the region 2 of the certificate `squareCert829`. -/
theorem squareRegion829x2_ok : squareBndRegion squareCert829 squareRegion829x2
    1858304056661752185 = true := by
  decide +kernel

/-- The check of the region 3 of the certificate `squareCert829`. -/
theorem squareRegion829x3_ok : squareBndRegion squareCert829 squareRegion829x3
    506581212499802015 = true := by
  decide +kernel

/-- The check of the region 4 of the certificate `squareCert829`. -/
theorem squareRegion829x4_ok : squareBndRegion squareCert829 squareRegion829x4
    1037199428695269 = true := by
  decide +kernel

/-- The check of the region 5 of the certificate `squareCert829`. -/
theorem squareRegion829x5_ok : squareBndRegion squareCert829 squareRegion829x5
    615817179551187521 = true := by
  decide +kernel

/-- The check of the region 6 of the certificate `squareCert829`. -/
theorem squareRegion829x6_ok : squareBndRegion squareCert829 squareRegion829x6
    88576367754630374 = true := by
  decide +kernel

end QED.FourLoop.GroupV.OtherFive
