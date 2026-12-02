/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 67, 68, 69 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 67 passes (481 leaves). -/
theorem face8Chk67 : face8Jobs67.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 68 passes (478 leaves). -/
theorem face8Chk68 : face8Jobs68.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 69 passes (460 leaves). -/
theorem face8Chk69 : face8Jobs69.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
