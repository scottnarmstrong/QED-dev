/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowStored
public import QED.FourLoop.LoopC.NumC.Row.MatrixOk
public import QED.FourLoop.LoopC.NumC.Row.Res00_0
public import QED.FourLoop.LoopC.NumC.Row.Res00_1
public import QED.FourLoop.LoopC.NumC.Row.Res01_0
public import QED.FourLoop.LoopC.NumC.Row.Res02_0
public import QED.FourLoop.LoopC.NumC.Row.Res03_0
public import QED.FourLoop.LoopC.NumC.Row.Res04_0
public import QED.FourLoop.LoopC.NumC.Row.Res05_0
public import QED.FourLoop.LoopC.NumC.Row.Res05_1

/-!
# The checks of the row
-/

@[expose] public section

namespace QED.FourLoop.LoopC.NumC.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

/-! ### The leg 0 -/

theorem res0 : Stored.FinChecks N cs leg0 :=
  ⟨_, _, sum_ok, by
  simpa [leg0] using ⟨res0_0, res0_1⟩⟩

/-! ### The leg 1 -/

theorem res1 : Stored.FinChecks N cs leg1 :=
  ⟨_, _, sum_ok, by
  simpa [leg1] using res1_0⟩

/-! ### The leg 2 -/

theorem res2 : Stored.FinChecks N cs leg2 :=
  ⟨_, _, sum_ok, by
  simpa [leg2] using res2_0⟩

/-! ### The leg 3 -/

theorem res3 : Stored.FinChecks N cs leg3 :=
  ⟨_, _, sum_ok, by
  simpa [leg3] using res3_0⟩

/-! ### The leg 4 -/

theorem res4 : Stored.FinChecks N cs leg4 :=
  ⟨_, _, sum_ok, by
  simpa [leg4] using res4_0⟩

/-! ### The leg 5 -/

theorem res5 : Stored.FarChecks N cs legFar :=
  ⟨_, _, sum_ok, by
  simpa [legFar] using ⟨res5_0, res5_1⟩⟩

end

end QED.FourLoop.LoopC.NumC.Row
