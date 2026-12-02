/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 157, 158, 159 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 157 passes (264 leaves). -/
theorem face8Chk157 : face8Jobs157.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 158 passes (264 leaves). -/
theorem face8Chk158 : face8Jobs158.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 159 passes (264 leaves). -/
theorem face8Chk159 : face8Jobs159.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
