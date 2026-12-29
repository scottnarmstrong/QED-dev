/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndSquareCerts14

/-!
# Checks of the regions of the functions of the other five sets with a squared numerator, part 114

The kernel evaluates the check of each region in a theorem of its own, so that it needs less memory.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- The check of the region 13 of the certificate `squareCert845`. -/
theorem squareRegion845x13_ok : squareBndRegion squareCert845 squareRegion845x13
    5544131610593388 = true := by
  decide +kernel

/-- The check of the region 14 of the certificate `squareCert845`. -/
theorem squareRegion845x14_ok : squareBndRegion squareCert845 squareRegion845x14
    1322360662645137 = true := by
  decide +kernel

/-- The check of the region 15 of the certificate `squareCert845`. -/
theorem squareRegion845x15_ok : squareBndRegion squareCert845 squareRegion845x15
    7107711683629962 = true := by
  decide +kernel

/-- The check of the region 16 of the certificate `squareCert845`. -/
theorem squareRegion845x16_ok : squareBndRegion squareCert845 squareRegion845x16
    2933593318039409 = true := by
  decide +kernel

end QED.FourLoop.GroupV.OtherFive
