/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 2670 to 2718
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_2670 : testFrom (sol.relOk) 2670 13 = true := by
  decide +kernel

theorem relations_2683 : testFrom (sol.relOk) 2683 19 = true := by
  decide +kernel

theorem relations_2702 : testFrom (sol.relOk) 2702 7 = true := by
  decide +kernel

theorem relations_2709 : testFrom (sol.relOk) 2709 10 = true := by
  decide +kernel

theorem relations56 : Range (fun i => sol.relOk i = true) 2670 2719 :=
  ((Range.of_test relations_2670).append
    (Range.of_test relations_2683)).append
    ((Range.of_test relations_2702).append
    (Range.of_test relations_2709))

end QED.FourLoop.LoopC.NumC.Solution
