/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 2652 to 2704
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_2652 : testFrom (sol.relOk) 2652 12 = true := by
  decide +kernel

theorem relations_2664 : testFrom (sol.relOk) 2664 7 = true := by
  decide +kernel

theorem relations_2671 : testFrom (sol.relOk) 2671 7 = true := by
  decide +kernel

theorem relations_2678 : testFrom (sol.relOk) 2678 18 = true := by
  decide +kernel

theorem relations_2696 : testFrom (sol.relOk) 2696 9 = true := by
  decide +kernel

theorem relations53 : Range (fun i => sol.relOk i = true) 2652 2705 :=
  ((Range.of_test relations_2652).append
    (Range.of_test relations_2664)).append
    ((Range.of_test relations_2671).append
    ((Range.of_test relations_2678).append
    (Range.of_test relations_2696)))

end QED.FourLoop.LoopB.NumB.System
