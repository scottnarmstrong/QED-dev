/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 160, 161, 162 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 160 passes (264 leaves). -/
theorem face8Chk160 : face8Jobs160.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 161 passes (264 leaves). -/
theorem face8Chk161 : face8Jobs161.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 162 passes (264 leaves). -/
theorem face8Chk162 : face8Jobs162.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
