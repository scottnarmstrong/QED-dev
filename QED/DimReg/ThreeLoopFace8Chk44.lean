/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 130, 131, 132 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 130 passes (272 leaves). -/
theorem face8Chk130 : face8Jobs130.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 131 passes (489 leaves). -/
theorem face8Chk131 : face8Jobs131.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 132 passes (268 leaves). -/
theorem face8Chk132 : face8Jobs132.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
