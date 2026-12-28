/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 2624 to 2634
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_2624 : testFrom (sol.relOk) 2624 11 = true := by
  decide +kernel

theorem relations49 : Range (fun i => sol.relOk i = true) 2624 2635 :=
  Range.of_test relations_2624

end QED.FourLoop.LoopB.NumB.System
