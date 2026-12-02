/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 25, 26, 27 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 25 passes (488 leaves). -/
theorem face8Chk25 : face8Jobs25.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 26 passes (488 leaves). -/
theorem face8Chk26 : face8Jobs26.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 27 passes (488 leaves). -/
theorem face8Chk27 : face8Jobs27.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
