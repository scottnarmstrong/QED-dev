/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 181, 182, 183 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 181 passes (253 leaves). -/
theorem face8Chk181 : face8Jobs181.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 182 passes (253 leaves). -/
theorem face8Chk182 : face8Jobs182.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 183 passes (490 leaves). -/
theorem face8Chk183 : face8Jobs183.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
