/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 70, 71, 72 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 70 passes (460 leaves). -/
theorem face8Chk70 : face8Jobs70.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 71 passes (450 leaves). -/
theorem face8Chk71 : face8Jobs71.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 72 passes (442 leaves). -/
theorem face8Chk72 : face8Jobs72.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
