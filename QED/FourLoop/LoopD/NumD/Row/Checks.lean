/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowStored
public import QED.FourLoop.LoopD.NumD.Row.Leg00
public import QED.FourLoop.LoopD.NumD.Row.Leg01
public import QED.FourLoop.LoopD.NumD.Row.Leg02
public import QED.FourLoop.LoopD.NumD.Row.Leg03
public import QED.FourLoop.LoopD.NumD.Row.Leg04
public import QED.FourLoop.LoopD.NumD.Row.Leg05
public import QED.FourLoop.LoopD.NumD.Row.MatrixOk
public import QED.FourLoop.LoopD.NumD.Row.Res00_0
public import QED.FourLoop.LoopD.NumD.Row.Res01_0
public import QED.FourLoop.LoopD.NumD.Row.Res02_0
public import QED.FourLoop.LoopD.NumD.Row.Res02_1
public import QED.FourLoop.LoopD.NumD.Row.Res03_0
public import QED.FourLoop.LoopD.NumD.Row.Res03_1
public import QED.FourLoop.LoopD.NumD.Row.Res04_0
public import QED.FourLoop.LoopD.NumD.Row.Res05_0
public import QED.FourLoop.LoopD.NumD.Row.Res05_1

/-!
# The checks of the row
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

/-! ### The leg 0 -/

theorem res0 : Stored.FinChecks N cs leg0 :=
  ⟨_, _, sum_ok, by
  simpa [leg0] using res0_0⟩

/-! ### The leg 1 -/

theorem res1 : Stored.FinChecks N cs leg1 :=
  ⟨_, _, sum_ok, by
  simpa [leg1] using res1_0⟩

/-! ### The leg 2 -/

theorem res2 : Stored.FinChecks N cs leg2 :=
  ⟨_, _, sum_ok, by
  simpa [leg2] using ⟨res2_0, res2_1⟩⟩

/-! ### The leg 3 -/

theorem res3 : Stored.FinChecks N cs leg3 :=
  ⟨_, _, sum_ok, by
  simpa [leg3] using ⟨res3_0, res3_1⟩⟩

/-! ### The leg 4 -/

theorem res4 : Stored.FinChecks N cs leg4 :=
  ⟨_, _, sum_ok, by
  simpa [leg4] using res4_0⟩

/-! ### The leg 5 -/

theorem res5 : Stored.FarChecks N cs legFar :=
  ⟨_, _, sum_ok, by
  simpa [legFar] using ⟨res5_0, res5_1⟩⟩

end

end QED.FourLoop.LoopD.NumD.Row
