/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndSquareCerts4

/-!
# Checks of the regions of the functions of the other five sets with a squared numerator, part 36

The kernel evaluates the check of each region in a theorem of its own, so that it needs less memory.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- The check of the region 10 of the certificate `squareCert831`. -/
theorem squareRegion831x10_ok : squareBndRegion squareCert831 squareRegion831x10
    2197372099323664511 = true := by
  decide +kernel

/-- The check of the region 11 of the certificate `squareCert831`. -/
theorem squareRegion831x11_ok : squareBndRegion squareCert831 squareRegion831x11
    761093255434260 = true := by
  decide +kernel

/-- The check of the region 12 of the certificate `squareCert831`. -/
theorem squareRegion831x12_ok : squareBndRegion squareCert831 squareRegion831x12
    992516375779086357 = true := by
  decide +kernel

/-- The check of the region 13 of the certificate `squareCert831`. -/
theorem squareRegion831x13_ok : squareBndRegion squareCert831 squareRegion831x13
    3095747928981728 = true := by
  decide +kernel

/-- The check of the region 14 of the certificate `squareCert831`. -/
theorem squareRegion831x14_ok : squareBndRegion squareCert831 squareRegion831x14
    257445491659564612 = true := by
  decide +kernel

/-- The check of the region 15 of the certificate `squareCert831`. -/
theorem squareRegion831x15_ok : squareBndRegion squareCert831 squareRegion831x15
    593518714665484 = true := by
  decide +kernel

/-- The check of the region 16 of the certificate `squareCert831`. -/
theorem squareRegion831x16_ok : squareBndRegion squareCert831 squareRegion831x16
    17629415176832733122 = true := by
  decide +kernel

end QED.FourLoop.GroupV.OtherFive
