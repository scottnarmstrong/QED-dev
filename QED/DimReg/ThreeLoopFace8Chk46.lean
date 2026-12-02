/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 136, 137, 138 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 136 passes (268 leaves). -/
theorem face8Chk136 : face8Jobs136.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 137 passes (268 leaves). -/
theorem face8Chk137 : face8Jobs137.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 138 passes (268 leaves). -/
theorem face8Chk138 : face8Jobs138.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
