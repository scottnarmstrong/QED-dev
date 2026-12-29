/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndSquareCerts5

/-!
# Checks of the regions of the functions of the other five sets with a squared numerator, part 43

The kernel evaluates the check of each region in a theorem of its own, so that it needs less memory.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- The check of the region 7 of the certificate `squareCert832`. -/
theorem squareRegion832x7_ok : squareBndRegion squareCert832 squareRegion832x7
    18792294313951085 = true := by
  decide +kernel

/-- The check of the region 8 of the certificate `squareCert832`. -/
theorem squareRegion832x8_ok : squareBndRegion squareCert832 squareRegion832x8
    6326207763825084 = true := by
  decide +kernel

end QED.FourLoop.GroupV.OtherFive
