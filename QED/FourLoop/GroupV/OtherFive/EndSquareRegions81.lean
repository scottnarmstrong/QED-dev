/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndSquareCerts10

/-!
# Checks of the regions of the functions of the other five sets with a squared numerator, part 81

The kernel evaluates the check of each region in a theorem of its own, so that it needs less memory.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- The check of the region 4 of the certificate `squareCert841`. -/
theorem squareRegion841x4_ok : squareBndRegion squareCert841 squareRegion841x4
    168409517066511756 = true := by
  decide +kernel

end QED.FourLoop.GroupV.OtherFive
