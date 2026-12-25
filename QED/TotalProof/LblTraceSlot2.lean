/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblTraceData
public import QED.TotalProof.LblTraceEngine

/-! # The contraction of the slot `(0, 3)`, evaluated by the kernel -/

public section

namespace QED.TotalProof.Lbl.Tr

theorem slot20_eq : slot 0 3 0 = some slotPoly20 := by decide +kernel

theorem slot21_eq : slot 0 3 1 = some slotPoly21 := by decide +kernel

theorem slot22_eq : slot 0 3 2 = some slotPoly22 := by decide +kernel

end QED.TotalProof.Lbl.Tr

end
