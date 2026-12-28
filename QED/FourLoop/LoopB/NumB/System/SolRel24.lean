/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 1666 to 1666
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_1666 : testFrom (sol.relOk) 1666 1 = true := by
  decide +kernel

theorem relations24 : Range (fun i => sol.relOk i = true) 1666 1667 :=
  Range.of_test relations_1666

end QED.FourLoop.LoopB.NumB.System
