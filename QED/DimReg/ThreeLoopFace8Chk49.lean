/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 145, 146, 147 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 145 passes (267 leaves). -/
theorem face8Chk145 : face8Jobs145.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 146 passes (267 leaves). -/
theorem face8Chk146 : face8Jobs146.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 147 passes (489 leaves). -/
theorem face8Chk147 : face8Jobs147.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
