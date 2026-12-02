/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Jobs

/-!
# Pieces 190, 191, 192 of the sector check of `G₈` (generated)

Kernel checks of `QED.DimReg.ThreeLoop.chkJob8` on the pieces of
`QED.DimReg.ThreeLoopFace8Jobs`.
-/

public section

namespace QED.DimReg.ThreeLoop

/-- Check 190 passes (250 leaves). -/
theorem face8Chk190 : face8Jobs190.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 191 passes (490 leaves). -/
theorem face8Chk191 : face8Jobs191.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

/-- Check 192 passes (490 leaves). -/
theorem face8Chk192 : face8Jobs192.all (fun x => chkJob8 x.1 x.2) = true := by
  decide +kernel

end QED.DimReg.ThreeLoop
