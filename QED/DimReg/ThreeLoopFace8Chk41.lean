/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 121, 122, 123 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 121 passes (483 leaves). -/
theorem face8Chk121 : face8Jobs121.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 122 passes (483 leaves). -/
theorem face8Chk122 : face8Jobs122.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 123 passes (490 leaves). -/
theorem face8Chk123 : face8Jobs123.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
