/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 97, 98, 99 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 97 passes (383 leaves). -/
theorem face8Chk97 : face8Jobs97.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 98 passes (383 leaves). -/
theorem face8Chk98 : face8Jobs98.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 99 passes (377 leaves). -/
theorem face8Chk99 : face8Jobs99.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
