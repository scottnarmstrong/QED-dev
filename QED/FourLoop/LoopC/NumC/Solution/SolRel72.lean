/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 3216 to 3248
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_3216 : testFrom (sol.relOk) 3216 5 = true := by
  decide +kernel

theorem relations_3221 : testFrom (sol.relOk) 3221 3 = true := by
  decide +kernel

theorem relations_3224 : testFrom (sol.relOk) 3224 7 = true := by
  decide +kernel

theorem relations_3231 : testFrom (sol.relOk) 3231 9 = true := by
  decide +kernel

theorem relations_3240 : testFrom (sol.relOk) 3240 9 = true := by
  decide +kernel

theorem relations72 : Range (fun i => sol.relOk i = true) 3216 3249 :=
  ((Range.of_test relations_3216).append
    (Range.of_test relations_3221)).append
    ((Range.of_test relations_3224).append
    ((Range.of_test relations_3231).append
    (Range.of_test relations_3240)))

end QED.FourLoop.LoopC.NumC.Solution
