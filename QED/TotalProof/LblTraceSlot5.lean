/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblTraceData
public import QED.TotalProof.LblTraceEngine

/-! # The contraction of the slot `(2, 3)`, evaluated by the kernel -/

public section

namespace QED.TotalProof.Lbl.Tr

theorem slot50_eq : slot 2 3 0 = some slotPoly50 := by decide +kernel

theorem slot51_eq : slot 2 3 1 = some slotPoly51 := by decide +kernel

theorem slot52_eq : slot 2 3 2 = some slotPoly52 := by decide +kernel

end QED.TotalProof.Lbl.Tr

end
