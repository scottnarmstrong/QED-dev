/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 61, 62, 63 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 61 passes (490 leaves). -/
theorem face8Chk61 : face8Jobs61.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 62 passes (487 leaves). -/
theorem face8Chk62 : face8Jobs62.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 63 passes (487 leaves). -/
theorem face8Chk63 : face8Jobs63.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
