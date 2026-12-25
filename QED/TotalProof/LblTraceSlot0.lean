/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblTraceData
public import QED.TotalProof.LblTraceEngine

/-! # The contraction of the slot `(0, 1)`, evaluated by the kernel -/

public section

namespace QED.TotalProof.Lbl.Tr

theorem slot00_eq : slot 0 1 0 = some slotPoly00 := by decide +kernel

theorem slot01_eq : slot 0 1 1 = some slotPoly01 := by decide +kernel

theorem slot02_eq : slot 0 1 2 = some slotPoly02 := by decide +kernel

end QED.TotalProof.Lbl.Tr

end
