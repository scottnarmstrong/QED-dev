/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 148, 149, 150 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 148 passes (489 leaves). -/
theorem face8Chk148 : face8Jobs148.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 149 passes (488 leaves). -/
theorem face8Chk149 : face8Jobs149.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 150 passes (264 leaves). -/
theorem face8Chk150 : face8Jobs150.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
