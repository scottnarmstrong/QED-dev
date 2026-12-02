/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 58, 59, 60 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 58 passes (490 leaves). -/
theorem face8Chk58 : face8Jobs58.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 59 passes (490 leaves). -/
theorem face8Chk59 : face8Jobs59.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 60 passes (490 leaves). -/
theorem face8Chk60 : face8Jobs60.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
