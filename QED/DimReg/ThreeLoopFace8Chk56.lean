/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 166, 167, 168 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 166 passes (263 leaves). -/
theorem face8Chk166 : face8Jobs166.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 167 passes (263 leaves). -/
theorem face8Chk167 : face8Jobs167.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 168 passes (263 leaves). -/
theorem face8Chk168 : face8Jobs168.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
