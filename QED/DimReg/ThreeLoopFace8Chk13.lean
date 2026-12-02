/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 37, 38, 39 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 37 passes (459 leaves). -/
theorem face8Chk37 : face8Jobs37.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 38 passes (459 leaves). -/
theorem face8Chk38 : face8Jobs38.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 39 passes (459 leaves). -/
theorem face8Chk39 : face8Jobs39.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
