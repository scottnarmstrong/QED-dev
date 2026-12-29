/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndSquareCerts5

/-!
# Checks of the regions of the functions of the other five sets with a squared numerator, part 45

The kernel evaluates the check of each region in a theorem of its own, so that it needs less memory.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- The check of the region 10 of the certificate `squareCert832`. -/
theorem squareRegion832x10_ok : squareBndRegion squareCert832 squareRegion832x10
    1956278007469082872 = true := by
  decide +kernel

end QED.FourLoop.GroupV.OtherFive
