/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndSquareCerts5
public import QED.FourLoop.GroupV.OtherFive.EndSquareCerts6

/-!
# Checks of the regions of the functions of the other five sets with a squared numerator, part 50

The kernel evaluates the check of each region in a theorem of its own, so that it needs less memory.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- The check of the region 15 of the certificate `squareCert832`. -/
theorem squareRegion832x15_ok : squareBndRegion squareCert832 squareRegion832x15
    5613188674178065 = true := by
  decide +kernel

/-- The check of the region 16 of the certificate `squareCert832`. -/
theorem squareRegion832x16_ok : squareBndRegion squareCert832 squareRegion832x16
    82919383925243689229 = true := by
  decide +kernel

/-- The check of the region 1 of the certificate `squareCert833`. -/
theorem squareRegion833x1_ok : squareBndRegion squareCert833 squareRegion833x1
    44602366154920135846 = true := by
  decide +kernel

/-- The check of the region 2 of the certificate `squareCert833`. -/
theorem squareRegion833x2_ok : squareBndRegion squareCert833 squareRegion833x2
    280992058617385598 = true := by
  decide +kernel

end QED.FourLoop.GroupV.OtherFive
