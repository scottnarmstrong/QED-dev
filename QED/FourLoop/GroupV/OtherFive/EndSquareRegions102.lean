/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndSquareCerts13

/-!
# Checks of the regions of the functions of the other five sets with a squared numerator, part 102

The kernel evaluates the check of each region in a theorem of its own, so that it needs less memory.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- The check of the region 1 of the certificate `squareCert844`. -/
theorem squareRegion844x1_ok : squareBndRegion squareCert844 squareRegion844x1
    655066131883580976208 = true := by
  decide +kernel

end QED.FourLoop.GroupV.OtherFive
