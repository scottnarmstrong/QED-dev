/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 55, 56, 57 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 55 passes (470 leaves). -/
theorem face8Chk55 : face8Jobs55.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 56 passes (490 leaves). -/
theorem face8Chk56 : face8Jobs56.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 57 passes (490 leaves). -/
theorem face8Chk57 : face8Jobs57.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
