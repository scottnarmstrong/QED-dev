/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndSquareCerts7

/-!
# Checks of the regions of the functions of the other five sets with a squared numerator, part 62

The kernel evaluates the check of each region in a theorem of its own, so that it needs less memory.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- The check of the region 8 of the certificate `squareCert836`. -/
theorem squareRegion836x8_ok : squareBndRegion squareCert836 squareRegion836x8
    67148027608643868 = true := by
  decide +kernel

/-- The check of the region 9 of the certificate `squareCert836`. -/
theorem squareRegion836x9_ok : squareBndRegion squareCert836 squareRegion836x9
    33817320563038523 = true := by
  decide +kernel

/-- The check of the region 10 of the certificate `squareCert836`. -/
theorem squareRegion836x10_ok : squareBndRegion squareCert836 squareRegion836x10
    3679698561084814 = true := by
  decide +kernel

/-- The check of the region 11 of the certificate `squareCert836`. -/
theorem squareRegion836x11_ok : squareBndRegion squareCert836 squareRegion836x11
    565780850694070 = true := by
  decide +kernel

end QED.FourLoop.GroupV.OtherFive
