/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 109, 110, 111 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 109 passes (479 leaves). -/
theorem face8Chk109 : face8Jobs109.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 110 passes (479 leaves). -/
theorem face8Chk110 : face8Jobs110.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 111 passes (337 leaves). -/
theorem face8Chk111 : face8Jobs111.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
