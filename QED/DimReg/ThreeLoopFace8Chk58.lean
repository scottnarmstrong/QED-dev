/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 172, 173, 174 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 172 passes (488 leaves). -/
theorem face8Chk172 : face8Jobs172.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 173 passes (255 leaves). -/
theorem face8Chk173 : face8Jobs173.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 174 passes (255 leaves). -/
theorem face8Chk174 : face8Jobs174.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
