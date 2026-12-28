/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 3166 to 3215
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_3166 : testFrom (sol.relOk) 3166 8 = true := by
  decide +kernel

theorem relations_3174 : testFrom (sol.relOk) 3174 15 = true := by
  decide +kernel

theorem relations_3189 : testFrom (sol.relOk) 3189 15 = true := by
  decide +kernel

theorem relations_3204 : testFrom (sol.relOk) 3204 7 = true := by
  decide +kernel

theorem relations_3211 : testFrom (sol.relOk) 3211 5 = true := by
  decide +kernel

theorem relations71 : Range (fun i => sol.relOk i = true) 3166 3216 :=
  ((Range.of_test relations_3166).append
    (Range.of_test relations_3174)).append
    ((Range.of_test relations_3189).append
    ((Range.of_test relations_3204).append
    (Range.of_test relations_3211)))

end QED.FourLoop.LoopC.NumC.Solution
