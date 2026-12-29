/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndSquareCerts12

/-!
# Checks of the regions of the functions of the other five sets with a squared numerator, part 100

The kernel evaluates the check of each region in a theorem of its own, so that it needs less memory.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- The check of the region 12 of the certificate `squareCert843`. -/
theorem squareRegion843x12_ok : squareBndRegion squareCert843 squareRegion843x12
    9149373637222925 = true := by
  decide +kernel

/-- The check of the region 13 of the certificate `squareCert843`. -/
theorem squareRegion843x13_ok : squareBndRegion squareCert843 squareRegion843x13
    93965806508429533 = true := by
  decide +kernel

/-- The check of the region 14 of the certificate `squareCert843`. -/
theorem squareRegion843x14_ok : squareBndRegion squareCert843 squareRegion843x14
    19519217007024241 = true := by
  decide +kernel

end QED.FourLoop.GroupV.OtherFive
