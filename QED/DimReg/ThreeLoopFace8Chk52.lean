/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 154, 155, 156 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 154 passes (264 leaves). -/
theorem face8Chk154 : face8Jobs154.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 155 passes (264 leaves). -/
theorem face8Chk155 : face8Jobs155.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 156 passes (264 leaves). -/
theorem face8Chk156 : face8Jobs156.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
