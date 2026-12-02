/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 118, 119, 120 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 118 passes (486 leaves). -/
theorem face8Chk118 : face8Jobs118.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 119 passes (486 leaves). -/
theorem face8Chk119 : face8Jobs119.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 120 passes (486 leaves). -/
theorem face8Chk120 : face8Jobs120.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
