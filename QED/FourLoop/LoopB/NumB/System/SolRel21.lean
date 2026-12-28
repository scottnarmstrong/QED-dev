/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 1530 to 1530
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_1530 : testFrom (sol.relOk) 1530 1 = true := by
  decide +kernel

theorem relations21 : Range (fun i => sol.relOk i = true) 1530 1531 :=
  Range.of_test relations_1530

end QED.FourLoop.LoopB.NumB.System
