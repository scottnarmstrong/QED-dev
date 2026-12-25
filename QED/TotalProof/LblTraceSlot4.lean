/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblTraceData
public import QED.TotalProof.LblTraceEngine

/-! # The contraction of the slot `(2, 2)`, evaluated by the kernel -/

public section

namespace QED.TotalProof.Lbl.Tr

theorem slot40_eq : slot 2 2 0 = some slotPoly40 := by decide +kernel

theorem slot41_eq : slot 2 2 1 = some slotPoly41 := by decide +kernel

theorem slot42_eq : slot 2 2 2 = some slotPoly42 := by decide +kernel

end QED.TotalProof.Lbl.Tr

end
