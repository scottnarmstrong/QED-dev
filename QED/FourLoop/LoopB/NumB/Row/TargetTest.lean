/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.MatrixTest
public import QED.FourLoop.LoopB.NumB.Target.Names
public import QED.FourLoop.LoopB.NumB.Row.Names

/-!
# The target and the certificates
-/

@[expose] public section

namespace QED.FourLoop.LoopB.NumB.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.FourLoop.LoopB.Passage

noncomputable section

/-- **The stored row of the target** is the limit of its certificate at `d = 4`. -/
theorem tgt_test : ∀ i : Fin N,
    Cert.entTest (NumB.Target.pieces.cert NumB.Target.S) i 0 0 0 (tgtDen i) [tgtNum i] = true := by
  decide +kernel

end

end QED.FourLoop.LoopB.NumB.Row
