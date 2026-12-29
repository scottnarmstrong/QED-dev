/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndSquareCerts6
public import QED.FourLoop.GroupV.OtherFive.EndSquareCerts7

/-!
# Checks of the regions of the functions of the other five sets with a squared numerator, part 53

The kernel evaluates the check of each region in a theorem of its own, so that it needs less memory.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- The check of the region 2 of the certificate `squareCert834`. -/
theorem squareRegion834x2_ok : squareBndRegion squareCert834 squareRegion834x2
    200435632302618208 = true := by
  decide +kernel

/-- The check of the region 3 of the certificate `squareCert834`. -/
theorem squareRegion834x3_ok : squareBndRegion squareCert834 squareRegion834x3
    1317200987552419510 = true := by
  decide +kernel

/-- The check of the region 4 of the certificate `squareCert834`. -/
theorem squareRegion834x4_ok : squareBndRegion squareCert834 squareRegion834x4
    151716370223426437 = true := by
  decide +kernel

/-- The check of the region 5 of the certificate `squareCert834`. -/
theorem squareRegion834x5_ok : squareBndRegion squareCert834 squareRegion834x5
    4191639293810708 = true := by
  decide +kernel

/-- The check of the region 6 of the certificate `squareCert834`. -/
theorem squareRegion834x6_ok : squareBndRegion squareCert834 squareRegion834x6
    33126663436116 = true := by
  decide +kernel

/-- The check of the region 7 of the certificate `squareCert834`. -/
theorem squareRegion834x7_ok : squareBndRegion squareCert834 squareRegion834x7
    22806353990992726 = true := by
  decide +kernel

/-- The check of the region 8 of the certificate `squareCert834`. -/
theorem squareRegion834x8_ok : squareBndRegion squareCert834 squareRegion834x8
    25216148954686707 = true := by
  decide +kernel

/-- The check of the region 9 of the certificate `squareCert834`. -/
theorem squareRegion834x9_ok : squareBndRegion squareCert834 squareRegion834x9
    258369845562217735 = true := by
  decide +kernel

/-- The check of the region 10 of the certificate `squareCert834`. -/
theorem squareRegion834x10_ok : squareBndRegion squareCert834 squareRegion834x10
    118094515434749834 = true := by
  decide +kernel

/-- The check of the region 11 of the certificate `squareCert834`. -/
theorem squareRegion834x11_ok : squareBndRegion squareCert834 squareRegion834x11
    60024331141402056 = true := by
  decide +kernel

/-- The check of the region 12 of the certificate `squareCert834`. -/
theorem squareRegion834x12_ok : squareBndRegion squareCert834 squareRegion834x12
    39011988643983942 = true := by
  decide +kernel

/-- The check of the region 13 of the certificate `squareCert834`. -/
theorem squareRegion834x13_ok : squareBndRegion squareCert834 squareRegion834x13
    300109047851554 = true := by
  decide +kernel

/-- The check of the region 14 of the certificate `squareCert834`. -/
theorem squareRegion834x14_ok : squareBndRegion squareCert834 squareRegion834x14
    6682099510391 = true := by
  decide +kernel

/-- The check of the region 15 of the certificate `squareCert834`. -/
theorem squareRegion834x15_ok : squareBndRegion squareCert834 squareRegion834x15
    3932960008893035 = true := by
  decide +kernel

/-- The check of the region 16 of the certificate `squareCert834`. -/
theorem squareRegion834x16_ok : squareBndRegion squareCert834 squareRegion834x16
    72306337149628598 = true := by
  decide +kernel

/-- The check of the region 1 of the certificate `squareCert835`. -/
theorem squareRegion835x1_ok : squareBndRegion squareCert835 squareRegion835x1
    37671790726517623295 = true := by
  decide +kernel

/-- The check of the region 2 of the certificate `squareCert835`. -/
theorem squareRegion835x2_ok : squareBndRegion squareCert835 squareRegion835x2
    1960182364671895 = true := by
  decide +kernel

/-- The check of the region 3 of the certificate `squareCert835`. -/
theorem squareRegion835x3_ok : squareBndRegion squareCert835 squareRegion835x3
    20128105929975692 = true := by
  decide +kernel

/-- The check of the region 4 of the certificate `squareCert835`. -/
theorem squareRegion835x4_ok : squareBndRegion squareCert835 squareRegion835x4
    1410085401144723 = true := by
  decide +kernel

end QED.FourLoop.GroupV.OtherFive
