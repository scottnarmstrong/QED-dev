/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 133, 134, 135 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 133 passes (268 leaves). -/
theorem face8Chk133 : face8Jobs133.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 134 passes (268 leaves). -/
theorem face8Chk134 : face8Jobs134.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 135 passes (268 leaves). -/
theorem face8Chk135 : face8Jobs135.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
