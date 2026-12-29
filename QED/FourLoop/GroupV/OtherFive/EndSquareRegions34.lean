/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndSquareCerts3

/-!
# Checks of the regions of the functions of the other five sets with a squared numerator, part 34

The kernel evaluates the check of each region in a theorem of its own, so that it needs less memory.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- The check of the region 1 of the certificate `squareCert830`. -/
theorem squareRegion830x1_ok : squareBndRegion squareCert830 squareRegion830x1
    54800688948525494859 = true := by
  decide +kernel

/-- The check of the region 2 of the certificate `squareCert830`. -/
theorem squareRegion830x2_ok : squareBndRegion squareCert830 squareRegion830x2
    2331170139834870002 = true := by
  decide +kernel

/-- The check of the region 3 of the certificate `squareCert830`. -/
theorem squareRegion830x3_ok : squareBndRegion squareCert830 squareRegion830x3
    9384063684878641 = true := by
  decide +kernel

/-- The check of the region 4 of the certificate `squareCert830`. -/
theorem squareRegion830x4_ok : squareBndRegion squareCert830 squareRegion830x4
    1010716024162427 = true := by
  decide +kernel

/-- The check of the region 5 of the certificate `squareCert830`. -/
theorem squareRegion830x5_ok : squareBndRegion squareCert830 squareRegion830x5
    27972502508786091 = true := by
  decide +kernel

/-- The check of the region 6 of the certificate `squareCert830`. -/
theorem squareRegion830x6_ok : squareBndRegion squareCert830 squareRegion830x6
    2388660697802133 = true := by
  decide +kernel

/-- The check of the region 7 of the certificate `squareCert830`. -/
theorem squareRegion830x7_ok : squareBndRegion squareCert830 squareRegion830x7
    6735375298119490 = true := by
  decide +kernel

/-- The check of the region 8 of the certificate `squareCert830`. -/
theorem squareRegion830x8_ok : squareBndRegion squareCert830 squareRegion830x8
    3084098356816499 = true := by
  decide +kernel

/-- The check of the region 9 of the certificate `squareCert830`. -/
theorem squareRegion830x9_ok : squareBndRegion squareCert830 squareRegion830x9
    222101310456805944 = true := by
  decide +kernel

/-- The check of the region 10 of the certificate `squareCert830`. -/
theorem squareRegion830x10_ok : squareBndRegion squareCert830 squareRegion830x10
    75460182016458215 = true := by
  decide +kernel

/-- The check of the region 11 of the certificate `squareCert830`. -/
theorem squareRegion830x11_ok : squareBndRegion squareCert830 squareRegion830x11
    374271786716338 = true := by
  decide +kernel

/-- The check of the region 12 of the certificate `squareCert830`. -/
theorem squareRegion830x12_ok : squareBndRegion squareCert830 squareRegion830x12
    1139261530211870 = true := by
  decide +kernel

/-- The check of the region 13 of the certificate `squareCert830`. -/
theorem squareRegion830x13_ok : squareBndRegion squareCert830 squareRegion830x13
    998277872890415 = true := by
  decide +kernel

/-- The check of the region 14 of the certificate `squareCert830`. -/
theorem squareRegion830x14_ok : squareBndRegion squareCert830 squareRegion830x14
    402732416126363 = true := by
  decide +kernel

/-- The check of the region 15 of the certificate `squareCert830`. -/
theorem squareRegion830x15_ok : squareBndRegion squareCert830 squareRegion830x15
    3376477185591505 = true := by
  decide +kernel

/-- The check of the region 16 of the certificate `squareCert830`. -/
theorem squareRegion830x16_ok : squareBndRegion squareCert830 squareRegion830x16
    28471740603416866446 = true := by
  decide +kernel

end QED.FourLoop.GroupV.OtherFive
