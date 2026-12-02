/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 127, 128, 129 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 127 passes (276 leaves). -/
theorem face8Chk127 : face8Jobs127.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 128 passes (276 leaves). -/
theorem face8Chk128 : face8Jobs128.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 129 passes (272 leaves). -/
theorem face8Chk129 : face8Jobs129.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
