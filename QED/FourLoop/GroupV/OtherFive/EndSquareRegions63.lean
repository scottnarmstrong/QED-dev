/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndSquareCerts7

/-!
# Checks of the regions of the functions of the other five sets with a squared numerator, part 63

The kernel evaluates the check of each region in a theorem of its own, so that it needs less memory.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- The check of the region 12 of the certificate `squareCert836`. -/
theorem squareRegion836x12_ok : squareBndRegion squareCert836 squareRegion836x12
    831680950714835 = true := by
  decide +kernel

/-- The check of the region 13 of the certificate `squareCert836`. -/
theorem squareRegion836x13_ok : squareBndRegion squareCert836 squareRegion836x13
    1616686825095668 = true := by
  decide +kernel

/-- The check of the region 14 of the certificate `squareCert836`. -/
theorem squareRegion836x14_ok : squareBndRegion squareCert836 squareRegion836x14
    6540616314511497 = true := by
  decide +kernel

/-- The check of the region 15 of the certificate `squareCert836`. -/
theorem squareRegion836x15_ok : squareBndRegion squareCert836 squareRegion836x15
    11426406650462069 = true := by
  decide +kernel

/-- The check of the region 16 of the certificate `squareCert836`. -/
theorem squareRegion836x16_ok : squareBndRegion squareCert836 squareRegion836x16
    1795065916286963 = true := by
  decide +kernel

end QED.FourLoop.GroupV.OtherFive
