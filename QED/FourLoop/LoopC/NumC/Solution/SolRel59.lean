/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 2824 to 2847
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_2824 : testFrom (sol.relOk) 2824 1 = true := by
  decide +kernel

theorem relations_2825 : testFrom (sol.relOk) 2825 1 = true := by
  decide +kernel

theorem relations_2826 : testFrom (sol.relOk) 2826 6 = true := by
  decide +kernel

theorem relations_2832 : testFrom (sol.relOk) 2832 10 = true := by
  decide +kernel

theorem relations_2842 : testFrom (sol.relOk) 2842 6 = true := by
  decide +kernel

theorem relations59 : Range (fun i => sol.relOk i = true) 2824 2848 :=
  ((Range.of_test relations_2824).append
    (Range.of_test relations_2825)).append
    ((Range.of_test relations_2826).append
    ((Range.of_test relations_2832).append
    (Range.of_test relations_2842)))

end QED.FourLoop.LoopC.NumC.Solution
