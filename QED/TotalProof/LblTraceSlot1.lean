/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblTraceData
public import QED.TotalProof.LblTraceEngine

/-! # The contraction of the slot `(0, 2)`, evaluated by the kernel -/

public section

namespace QED.TotalProof.Lbl.Tr

theorem slot10_eq : slot 0 2 0 = some slotPoly10 := by decide +kernel

theorem slot11_eq : slot 0 2 1 = some slotPoly11 := by decide +kernel

theorem slot12_eq : slot 0 2 2 = some slotPoly12 := by decide +kernel

end QED.TotalProof.Lbl.Tr

end
