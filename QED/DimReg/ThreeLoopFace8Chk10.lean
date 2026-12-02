/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 28, 29, 30 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 28 passes (486 leaves). -/
theorem face8Chk28 : face8Jobs28.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 29 passes (486 leaves). -/
theorem face8Chk29 : face8Jobs29.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 30 passes (489 leaves). -/
theorem face8Chk30 : face8Jobs30.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
