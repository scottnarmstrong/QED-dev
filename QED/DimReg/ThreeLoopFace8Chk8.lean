/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 22, 23, 24 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 22 passes (489 leaves). -/
theorem face8Chk22 : face8Jobs22.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 23 passes (489 leaves). -/
theorem face8Chk23 : face8Jobs23.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 24 passes (489 leaves). -/
theorem face8Chk24 : face8Jobs24.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
