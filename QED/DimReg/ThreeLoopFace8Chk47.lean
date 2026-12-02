/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 139, 140, 141 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 139 passes (267 leaves). -/
theorem face8Chk139 : face8Jobs139.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 140 passes (267 leaves). -/
theorem face8Chk140 : face8Jobs140.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 141 passes (267 leaves). -/
theorem face8Chk141 : face8Jobs141.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
