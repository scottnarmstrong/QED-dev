/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 2905 to 2949
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_2905 : testFrom (sol.relOk) 2905 1 = true := by
  decide +kernel

theorem relations_2906 : testFrom (sol.relOk) 2906 21 = true := by
  decide +kernel

theorem relations_2927 : testFrom (sol.relOk) 2927 13 = true := by
  decide +kernel

theorem relations_2940 : testFrom (sol.relOk) 2940 3 = true := by
  decide +kernel

theorem relations_2943 : testFrom (sol.relOk) 2943 7 = true := by
  decide +kernel

theorem relations62 : Range (fun i => sol.relOk i = true) 2905 2950 :=
  ((Range.of_test relations_2905).append
    (Range.of_test relations_2906)).append
    ((Range.of_test relations_2927).append
    ((Range.of_test relations_2940).append
    (Range.of_test relations_2943)))

end QED.FourLoop.LoopC.NumC.Solution
