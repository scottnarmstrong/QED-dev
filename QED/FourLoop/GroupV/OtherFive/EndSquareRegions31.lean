/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndSquareCerts3

/-!
# Checks of the regions of the functions of the other five sets with a squared numerator, part 31

The kernel evaluates the check of each region in a theorem of its own, so that it needs less memory.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- The check of the region 7 of the certificate `squareCert829`. -/
theorem squareRegion829x7_ok : squareBndRegion squareCert829 squareRegion829x7
    4953982124735143 = true := by
  decide +kernel

/-- The check of the region 8 of the certificate `squareCert829`. -/
theorem squareRegion829x8_ok : squareBndRegion squareCert829 squareRegion829x8
    3949447753330379 = true := by
  decide +kernel

/-- The check of the region 9 of the certificate `squareCert829`. -/
theorem squareRegion829x9_ok : squareBndRegion squareCert829 squareRegion829x9
    2336420986506713526 = true := by
  decide +kernel

/-- The check of the region 10 of the certificate `squareCert829`. -/
theorem squareRegion829x10_ok : squareBndRegion squareCert829 squareRegion829x10
    2041603982062885508 = true := by
  decide +kernel

/-- The check of the region 11 of the certificate `squareCert829`. -/
theorem squareRegion829x11_ok : squareBndRegion squareCert829 squareRegion829x11
    232280591795640174 = true := by
  decide +kernel

/-- The check of the region 12 of the certificate `squareCert829`. -/
theorem squareRegion829x12_ok : squareBndRegion squareCert829 squareRegion829x12
    1063210185573738458 = true := by
  decide +kernel

/-- The check of the region 13 of the certificate `squareCert829`. -/
theorem squareRegion829x13_ok : squareBndRegion squareCert829 squareRegion829x13
    65470345212707894 = true := by
  decide +kernel

/-- The check of the region 14 of the certificate `squareCert829`. -/
theorem squareRegion829x14_ok : squareBndRegion squareCert829 squareRegion829x14
    3402626607712867386 = true := by
  decide +kernel

end QED.FourLoop.GroupV.OtherFive
