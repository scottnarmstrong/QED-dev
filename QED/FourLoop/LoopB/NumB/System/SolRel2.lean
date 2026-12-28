/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 336 to 336
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_336 : testFrom (sol.relOk) 336 1 = true := by
  decide +kernel

theorem relations2 : Range (fun i => sol.relOk i = true) 336 337 :=
  Range.of_test relations_336

end QED.FourLoop.LoopB.NumB.System
