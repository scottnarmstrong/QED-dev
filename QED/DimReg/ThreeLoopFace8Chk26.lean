/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 76, 77, 78 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 76 passes (440 leaves). -/
theorem face8Chk76 : face8Jobs76.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 77 passes (440 leaves). -/
theorem face8Chk77 : face8Jobs77.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 78 passes (460 leaves). -/
theorem face8Chk78 : face8Jobs78.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
