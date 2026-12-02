/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 46, 47, 48 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 46 passes (485 leaves). -/
theorem face8Chk46 : face8Jobs46.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 47 passes (485 leaves). -/
theorem face8Chk47 : face8Jobs47.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 48 passes (484 leaves). -/
theorem face8Chk48 : face8Jobs48.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
