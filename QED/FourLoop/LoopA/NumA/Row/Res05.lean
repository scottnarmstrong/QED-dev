/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowStored
public import QED.FourLoop.LoopA.NumA.Row.MatrixOk
public import QED.FourLoop.LoopA.NumA.Row.Res05_0

/-!
# The leg 5
-/

@[expose] public section

namespace QED.FourLoop.LoopA.NumA.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

theorem res5 : Stored.FinChecks N cs leg5 :=
  ⟨_, _, sum_ok, by
  simpa [leg5] using res5_0⟩

end

end QED.FourLoop.LoopA.NumA.Row
