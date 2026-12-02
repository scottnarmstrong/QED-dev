/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 85, 86, 87 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 85 passes (426 leaves). -/
theorem face8Chk85 : face8Jobs85.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 86 passes (420 leaves). -/
theorem face8Chk86 : face8Jobs86.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 87 passes (414 leaves). -/
theorem face8Chk87 : face8Jobs87.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
