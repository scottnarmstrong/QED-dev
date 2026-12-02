/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 82, 83, 84 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 82 passes (452 leaves). -/
theorem face8Chk82 : face8Jobs82.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 83 passes (450 leaves). -/
theorem face8Chk83 : face8Jobs83.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 84 passes (426 leaves). -/
theorem face8Chk84 : face8Jobs84.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
