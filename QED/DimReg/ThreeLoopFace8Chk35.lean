/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 103, 104, 105 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 103 passes (355 leaves). -/
theorem face8Chk103 : face8Jobs103.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 104 passes (351 leaves). -/
theorem face8Chk104 : face8Jobs104.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 105 passes (347 leaves). -/
theorem face8Chk105 : face8Jobs105.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
