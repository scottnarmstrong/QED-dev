/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 115, 116, 117 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 115 passes (307 leaves). -/
theorem face8Chk115 : face8Jobs115.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 116 passes (302 leaves). -/
theorem face8Chk116 : face8Jobs116.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 117 passes (486 leaves). -/
theorem face8Chk117 : face8Jobs117.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
