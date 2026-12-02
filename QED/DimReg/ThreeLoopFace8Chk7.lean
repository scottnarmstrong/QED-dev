/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 19, 20, 21 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 19 passes (485 leaves). -/
theorem face8Chk19 : face8Jobs19.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 20 passes (486 leaves). -/
theorem face8Chk20 : face8Jobs20.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 21 passes (477 leaves). -/
theorem face8Chk21 : face8Jobs21.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
