/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndSquareCerts6

/-!
# Checks of the regions of the functions of the other five sets with a squared numerator, part 51

The kernel evaluates the check of each region in a theorem of its own, so that it needs less memory.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- The check of the region 3 of the certificate `squareCert833`. -/
theorem squareRegion833x3_ok : squareBndRegion squareCert833 squareRegion833x3
    1572420596340368337 = true := by
  decide +kernel

/-- The check of the region 4 of the certificate `squareCert833`. -/
theorem squareRegion833x4_ok : squareBndRegion squareCert833 squareRegion833x4
    151331286956725978 = true := by
  decide +kernel

/-- The check of the region 5 of the certificate `squareCert833`. -/
theorem squareRegion833x5_ok : squareBndRegion squareCert833 squareRegion833x5
    219211750808910469 = true := by
  decide +kernel

/-- The check of the region 6 of the certificate `squareCert833`. -/
theorem squareRegion833x6_ok : squareBndRegion squareCert833 squareRegion833x6
    80412380108896 = true := by
  decide +kernel

/-- The check of the region 7 of the certificate `squareCert833`. -/
theorem squareRegion833x7_ok : squareBndRegion squareCert833 squareRegion833x7
    47715571162950475 = true := by
  decide +kernel

/-- The check of the region 8 of the certificate `squareCert833`. -/
theorem squareRegion833x8_ok : squareBndRegion squareCert833 squareRegion833x8
    23831163293881689 = true := by
  decide +kernel

/-- The check of the region 9 of the certificate `squareCert833`. -/
theorem squareRegion833x9_ok : squareBndRegion squareCert833 squareRegion833x9
    1266218516784917480 = true := by
  decide +kernel

end QED.FourLoop.GroupV.OtherFive
