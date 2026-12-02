/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 49, 50, 51 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 49 passes (484 leaves). -/
theorem face8Chk49 : face8Jobs49.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 50 passes (483 leaves). -/
theorem face8Chk50 : face8Jobs50.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 51 passes (483 leaves). -/
theorem face8Chk51 : face8Jobs51.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
