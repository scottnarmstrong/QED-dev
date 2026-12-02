/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 13, 14, 15 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 13 passes (490 leaves). -/
theorem face8Chk13 : face8Jobs13.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 14 passes (478 leaves). -/
theorem face8Chk14 : face8Jobs14.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 15 passes (478 leaves). -/
theorem face8Chk15 : face8Jobs15.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
