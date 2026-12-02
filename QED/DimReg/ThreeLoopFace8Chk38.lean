/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 112, 113, 114 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 112 passes (327 leaves). -/
theorem face8Chk112 : face8Jobs112.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 113 passes (327 leaves). -/
theorem face8Chk113 : face8Jobs113.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 114 passes (317 leaves). -/
theorem face8Chk114 : face8Jobs114.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
