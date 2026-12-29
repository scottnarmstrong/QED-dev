/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndSquareCerts2

/-!
# Checks of the regions of the functions of the other five sets with a squared numerator, part 23

The kernel evaluates the check of each region in a theorem of its own, so that it needs less memory.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- The check of the region 7 of the certificate `squareCert826`. -/
theorem squareRegion826x7_ok : squareBndRegion squareCert826 squareRegion826x7
    64846955575432 = true := by
  decide +kernel

/-- The check of the region 8 of the certificate `squareCert826`. -/
theorem squareRegion826x8_ok : squareBndRegion squareCert826 squareRegion826x8
    5248852675803612 = true := by
  decide +kernel

end QED.FourLoop.GroupV.OtherFive
