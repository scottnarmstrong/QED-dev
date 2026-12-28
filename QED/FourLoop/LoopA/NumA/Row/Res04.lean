/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowStored
public import QED.FourLoop.LoopA.NumA.Row.MatrixOk
public import QED.FourLoop.LoopA.NumA.Row.Res04_0
public import QED.FourLoop.LoopA.NumA.Row.Res04_1

/-!
# The leg 4
-/

@[expose] public section

namespace QED.FourLoop.LoopA.NumA.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

theorem res4 : Stored.FinChecks N cs leg4 :=
  ⟨_, _, sum_ok, by
  simpa [leg4] using ⟨res4_0, res4_1⟩⟩

end

end QED.FourLoop.LoopA.NumA.Row
