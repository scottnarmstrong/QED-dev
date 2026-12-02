/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 94, 95, 96 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 94 passes (479 leaves). -/
theorem face8Chk94 : face8Jobs94.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 95 passes (397 leaves). -/
theorem face8Chk95 : face8Jobs95.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 96 passes (383 leaves). -/
theorem face8Chk96 : face8Jobs96.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
