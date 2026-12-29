/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndSquareCerts6

/-!
# Checks of the regions of the functions of the other five sets with a squared numerator, part 52

The kernel evaluates the check of each region in a theorem of its own, so that it needs less memory.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- The check of the region 10 of the certificate `squareCert833`. -/
theorem squareRegion833x10_ok : squareBndRegion squareCert833 squareRegion833x10
    579129056136463 = true := by
  decide +kernel

/-- The check of the region 11 of the certificate `squareCert833`. -/
theorem squareRegion833x11_ok : squareBndRegion squareCert833 squareRegion833x11
    63486405277907471 = true := by
  decide +kernel

/-- The check of the region 12 of the certificate `squareCert833`. -/
theorem squareRegion833x12_ok : squareBndRegion squareCert833 squareRegion833x12
    23985077331357403 = true := by
  decide +kernel

/-- The check of the region 13 of the certificate `squareCert833`. -/
theorem squareRegion833x13_ok : squareBndRegion squareCert833 squareRegion833x13
    130587510147422508 = true := by
  decide +kernel

/-- The check of the region 14 of the certificate `squareCert833`. -/
theorem squareRegion833x14_ok : squareBndRegion squareCert833 squareRegion833x14
    86653501189844 = true := by
  decide +kernel

/-- The check of the region 15 of the certificate `squareCert833`. -/
theorem squareRegion833x15_ok : squareBndRegion squareCert833 squareRegion833x15
    49260349651297725 = true := by
  decide +kernel

/-- The check of the region 16 of the certificate `squareCert833`. -/
theorem squareRegion833x16_ok : squareBndRegion squareCert833 squareRegion833x16
    16575557132764928 = true := by
  decide +kernel

/-- The check of the region 1 of the certificate `squareCert834`. -/
theorem squareRegion834x1_ok : squareBndRegion squareCert834 squareRegion834x1
    22788342620917653942 = true := by
  decide +kernel

end QED.FourLoop.GroupV.OtherFive
