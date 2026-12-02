/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 91, 92, 93 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 91 passes (400 leaves). -/
theorem face8Chk91 : face8Jobs91.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 92 passes (400 leaves). -/
theorem face8Chk92 : face8Jobs92.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 93 passes (479 leaves). -/
theorem face8Chk93 : face8Jobs93.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
