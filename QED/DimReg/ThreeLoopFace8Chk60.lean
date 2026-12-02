/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 178, 179, 180 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 178 passes (255 leaves). -/
theorem face8Chk178 : face8Jobs178.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 179 passes (253 leaves). -/
theorem face8Chk179 : face8Jobs179.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 180 passes (253 leaves). -/
theorem face8Chk180 : face8Jobs180.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
