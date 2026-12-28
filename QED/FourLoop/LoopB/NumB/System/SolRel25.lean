/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 1667 to 1710
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_1667 : testFrom (sol.relOk) 1667 25 = true := by
  decide +kernel

theorem relations_1692 : testFrom (sol.relOk) 1692 15 = true := by
  decide +kernel

theorem relations_1707 : testFrom (sol.relOk) 1707 4 = true := by
  decide +kernel

theorem relations25 : Range (fun i => sol.relOk i = true) 1667 1711 :=
  (Range.of_test relations_1667).append
    ((Range.of_test relations_1692).append
    (Range.of_test relations_1707))

end QED.FourLoop.LoopB.NumB.System
