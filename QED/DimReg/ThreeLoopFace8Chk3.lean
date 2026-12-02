/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 7, 8, 9 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 7 passes (490 leaves). -/
theorem face8Chk7 : face8Jobs7.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 8 passes (490 leaves). -/
theorem face8Chk8 : face8Jobs8.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 9 passes (482 leaves). -/
theorem face8Chk9 : face8Jobs9.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
