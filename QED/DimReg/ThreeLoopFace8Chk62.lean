/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 184, 185, 186 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 184 passes (490 leaves). -/
theorem face8Chk184 : face8Jobs184.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 185 passes (490 leaves). -/
theorem face8Chk185 : face8Jobs185.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 186 passes (490 leaves). -/
theorem face8Chk186 : face8Jobs186.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
