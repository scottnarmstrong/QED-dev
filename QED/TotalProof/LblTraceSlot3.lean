/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblTraceData
public import QED.TotalProof.LblTraceEngine

/-! # The contraction of the slot `(1, 3)`, evaluated by the kernel -/

public section

namespace QED.TotalProof.Lbl.Tr

theorem slot30_eq : slot 1 3 0 = some slotPoly30 := by decide +kernel

theorem slot31_eq : slot 1 3 1 = some slotPoly31 := by decide +kernel

theorem slot32_eq : slot 1 3 2 = some slotPoly32 := by decide +kernel

end QED.TotalProof.Lbl.Tr

end
