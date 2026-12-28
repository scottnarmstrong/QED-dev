/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 2476 to 2559
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_2476 : testFrom (sol.relOk) 2476 17 = true := by
  decide +kernel

theorem relations_2493 : testFrom (sol.relOk) 2493 22 = true := by
  decide +kernel

theorem relations_2515 : testFrom (sol.relOk) 2515 25 = true := by
  decide +kernel

theorem relations_2540 : testFrom (sol.relOk) 2540 18 = true := by
  decide +kernel

theorem relations_2558 : testFrom (sol.relOk) 2558 2 = true := by
  decide +kernel

theorem relations44 : Range (fun i => sol.relOk i = true) 2476 2560 :=
  ((Range.of_test relations_2476).append
    (Range.of_test relations_2493)).append
    ((Range.of_test relations_2515).append
    ((Range.of_test relations_2540).append
    (Range.of_test relations_2558)))

end QED.FourLoop.LoopB.NumB.System
