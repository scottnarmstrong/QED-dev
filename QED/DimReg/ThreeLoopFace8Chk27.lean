/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 79, 80, 81 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 79 passes (460 leaves). -/
theorem face8Chk79 : face8Jobs79.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 80 passes (453 leaves). -/
theorem face8Chk80 : face8Jobs80.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 81 passes (453 leaves). -/
theorem face8Chk81 : face8Jobs81.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
