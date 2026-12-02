/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 64, 65, 66 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 64 passes (485 leaves). -/
theorem face8Chk64 : face8Jobs64.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 65 passes (485 leaves). -/
theorem face8Chk65 : face8Jobs65.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 66 passes (489 leaves). -/
theorem face8Chk66 : face8Jobs66.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
