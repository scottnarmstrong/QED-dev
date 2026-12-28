/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 2705 to 2760
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_2705 : testFrom (sol.relOk) 2705 12 = true := by
  decide +kernel

theorem relations_2717 : testFrom (sol.relOk) 2717 11 = true := by
  decide +kernel

theorem relations_2728 : testFrom (sol.relOk) 2728 13 = true := by
  decide +kernel

theorem relations_2741 : testFrom (sol.relOk) 2741 16 = true := by
  decide +kernel

theorem relations_2757 : testFrom (sol.relOk) 2757 4 = true := by
  decide +kernel

theorem relations54 : Range (fun i => sol.relOk i = true) 2705 2761 :=
  ((Range.of_test relations_2705).append
    (Range.of_test relations_2717)).append
    ((Range.of_test relations_2728).append
    ((Range.of_test relations_2741).append
    (Range.of_test relations_2757)))

end QED.FourLoop.LoopB.NumB.System
