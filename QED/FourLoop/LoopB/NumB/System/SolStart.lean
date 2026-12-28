/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the layout and of the ends of the blocks
-/

@[expose] public section

open QED.FourLoop.Passage.Packed QED.FourLoop.LoopB.Passage
namespace QED.FourLoop.LoopB.NumB.System

theorem lay_eq : sol.Y = Lay.of 138 52 270 9 19 := rfl

theorem lay_ok : sol.Y.ok = true :=
  lay_eq ▸ Lay.of_ok (by norm_num) (by norm_num) (by norm_num)

theorem ends_ok : sol.endsOk = true := by
  decide +kernel

theorem start_ok : sol.startOk = true :=
  SolvedData.startOk_of lay_ok ends_ok

end QED.FourLoop.LoopB.NumB.System
