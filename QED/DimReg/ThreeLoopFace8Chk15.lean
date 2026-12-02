/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 43, 44, 45 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 43 passes (488 leaves). -/
theorem face8Chk43 : face8Jobs43.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 44 passes (485 leaves). -/
theorem face8Chk44 : face8Jobs44.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 45 passes (485 leaves). -/
theorem face8Chk45 : face8Jobs45.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
