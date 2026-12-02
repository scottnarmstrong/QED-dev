/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 40, 41, 42 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 40 passes (486 leaves). -/
theorem face8Chk40 : face8Jobs40.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 41 passes (486 leaves). -/
theorem face8Chk41 : face8Jobs41.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 42 passes (488 leaves). -/
theorem face8Chk42 : face8Jobs42.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
