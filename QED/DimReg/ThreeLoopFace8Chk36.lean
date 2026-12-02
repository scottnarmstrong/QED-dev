/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 106, 107, 108 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 106 passes (347 leaves). -/
theorem face8Chk106 : face8Jobs106.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 107 passes (484 leaves). -/
theorem face8Chk107 : face8Jobs107.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 108 passes (484 leaves). -/
theorem face8Chk108 : face8Jobs108.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
