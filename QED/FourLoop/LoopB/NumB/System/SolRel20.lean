/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 1516 to 1529
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_1516 : testFrom (sol.relOk) 1516 1 = true := by
  decide +kernel

theorem relations_1517 : testFrom (sol.relOk) 1517 2 = true := by
  decide +kernel

theorem relations_1519 : testFrom (sol.relOk) 1519 11 = true := by
  decide +kernel

theorem relations20 : Range (fun i => sol.relOk i = true) 1516 1530 :=
  (Range.of_test relations_1516).append
    ((Range.of_test relations_1517).append
    (Range.of_test relations_1519))

end QED.FourLoop.LoopB.NumB.System
