/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 175, 176, 177 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 175 passes (255 leaves). -/
theorem face8Chk175 : face8Jobs175.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 176 passes (255 leaves). -/
theorem face8Chk176 : face8Jobs176.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 177 passes (255 leaves). -/
theorem face8Chk177 : face8Jobs177.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
