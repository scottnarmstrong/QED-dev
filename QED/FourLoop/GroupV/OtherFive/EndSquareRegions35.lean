/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndSquareCerts4

/-!
# Checks of the regions of the functions of the other five sets with a squared numerator, part 35

The kernel evaluates the check of each region in a theorem of its own, so that it needs less memory.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- The check of the region 1 of the certificate `squareCert831`. -/
theorem squareRegion831x1_ok : squareBndRegion squareCert831 squareRegion831x1
    108618682447410013836 = true := by
  decide +kernel

/-- The check of the region 2 of the certificate `squareCert831`. -/
theorem squareRegion831x2_ok : squareBndRegion squareCert831 squareRegion831x2
    2477055580861488106 = true := by
  decide +kernel

/-- The check of the region 3 of the certificate `squareCert831`. -/
theorem squareRegion831x3_ok : squareBndRegion squareCert831 squareRegion831x3
    713763129412427499 = true := by
  decide +kernel

/-- The check of the region 4 of the certificate `squareCert831`. -/
theorem squareRegion831x4_ok : squareBndRegion squareCert831 squareRegion831x4
    184983947467909328 = true := by
  decide +kernel

/-- The check of the region 5 of the certificate `squareCert831`. -/
theorem squareRegion831x5_ok : squareBndRegion squareCert831 squareRegion831x5
    439569242427861654 = true := by
  decide +kernel

/-- The check of the region 6 of the certificate `squareCert831`. -/
theorem squareRegion831x6_ok : squareBndRegion squareCert831 squareRegion831x6
    66805551080241815 = true := by
  decide +kernel

/-- The check of the region 7 of the certificate `squareCert831`. -/
theorem squareRegion831x7_ok : squareBndRegion squareCert831 squareRegion831x7
    274958066984127045 = true := by
  decide +kernel

/-- The check of the region 8 of the certificate `squareCert831`. -/
theorem squareRegion831x8_ok : squareBndRegion squareCert831 squareRegion831x8
    54869879308701465 = true := by
  decide +kernel

/-- The check of the region 9 of the certificate `squareCert831`. -/
theorem squareRegion831x9_ok : squareBndRegion squareCert831 squareRegion831x9
    1946998770386167473 = true := by
  decide +kernel

end QED.FourLoop.GroupV.OtherFive
