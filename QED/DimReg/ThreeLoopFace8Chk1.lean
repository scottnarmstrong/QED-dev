/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 1, 2, 3 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 1 passes (490 leaves). -/
theorem face8Chk1 : face8Jobs1.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 2 passes (490 leaves). -/
theorem face8Chk2 : face8Jobs2.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 3 passes (489 leaves). -/
theorem face8Chk3 : face8Jobs3.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
