/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 142, 143, 144 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 142 passes (267 leaves). -/
theorem face8Chk142 : face8Jobs142.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 143 passes (267 leaves). -/
theorem face8Chk143 : face8Jobs143.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 144 passes (267 leaves). -/
theorem face8Chk144 : face8Jobs144.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
