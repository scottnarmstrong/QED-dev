/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 124, 125, 126 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 124 passes (490 leaves). -/
theorem face8Chk124 : face8Jobs124.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 125 passes (276 leaves). -/
theorem face8Chk125 : face8Jobs125.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 126 passes (276 leaves). -/
theorem face8Chk126 : face8Jobs126.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
