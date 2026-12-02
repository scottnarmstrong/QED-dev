/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 151, 152, 153 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 151 passes (264 leaves). -/
theorem face8Chk151 : face8Jobs151.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 152 passes (264 leaves). -/
theorem face8Chk152 : face8Jobs152.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 153 passes (264 leaves). -/
theorem face8Chk153 : face8Jobs153.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
