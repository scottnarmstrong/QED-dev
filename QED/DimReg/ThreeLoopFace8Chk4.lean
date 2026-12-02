/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 10, 11, 12 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 10 passes (481 leaves). -/
theorem face8Chk10 : face8Jobs10.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 11 passes (481 leaves). -/
theorem face8Chk11 : face8Jobs11.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 12 passes (490 leaves). -/
theorem face8Chk12 : face8Jobs12.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
