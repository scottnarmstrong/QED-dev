/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 3136 to 3165
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_3136 : testFrom (sol.relOk) 3136 1 = true := by
  decide +kernel

theorem relations_3137 : testFrom (sol.relOk) 3137 16 = true := by
  decide +kernel

theorem relations_3153 : testFrom (sol.relOk) 3153 4 = true := by
  decide +kernel

theorem relations_3157 : testFrom (sol.relOk) 3157 9 = true := by
  decide +kernel

theorem relations70 : Range (fun i => sol.relOk i = true) 3136 3166 :=
  ((Range.of_test relations_3136).append
    (Range.of_test relations_3137)).append
    ((Range.of_test relations_3153).append
    (Range.of_test relations_3157))

end QED.FourLoop.LoopC.NumC.Solution
