/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 16, 17, 18 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 16 passes (490 leaves). -/
theorem face8Chk16 : face8Jobs16.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 17 passes (490 leaves). -/
theorem face8Chk17 : face8Jobs17.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 18 passes (485 leaves). -/
theorem face8Chk18 : face8Jobs18.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
