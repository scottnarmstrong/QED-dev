/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndSquareCerts1

/-!
# Checks of the regions of the functions of the other five sets with a squared numerator, part 2

The kernel evaluates the check of each region in a theorem of its own, so that it needs less memory.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- The check of the region 2 of the certificate `squareCert825`. -/
theorem squareRegion825x2_ok : squareBndRegion squareCert825 squareRegion825x2
    1981584423420696852 = true := by
  decide +kernel

end QED.FourLoop.GroupV.OtherFive
