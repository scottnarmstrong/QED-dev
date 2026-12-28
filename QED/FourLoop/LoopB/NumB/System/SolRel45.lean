/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 2560 to 2560
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_2560 : testFrom (sol.relOk) 2560 1 = true := by
  decide +kernel

theorem relations45 : Range (fun i => sol.relOk i = true) 2560 2561 :=
  Range.of_test relations_2560

end QED.FourLoop.LoopB.NumB.System
