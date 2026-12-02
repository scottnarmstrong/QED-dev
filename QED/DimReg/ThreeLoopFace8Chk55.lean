/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 163, 164, 165 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 163 passes (264 leaves). -/
theorem face8Chk163 : face8Jobs163.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 164 passes (264 leaves). -/
theorem face8Chk164 : face8Jobs164.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 165 passes (263 leaves). -/
theorem face8Chk165 : face8Jobs165.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
