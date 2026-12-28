/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 2997 to 3023
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_2997 : testFrom (sol.relOk) 2997 6 = true := by
  decide +kernel

theorem relations_3003 : testFrom (sol.relOk) 3003 8 = true := by
  decide +kernel

theorem relations_3011 : testFrom (sol.relOk) 3011 5 = true := by
  decide +kernel

theorem relations_3016 : testFrom (sol.relOk) 3016 1 = true := by
  decide +kernel

theorem relations_3017 : testFrom (sol.relOk) 3017 2 = true := by
  decide +kernel

theorem relations_3019 : testFrom (sol.relOk) 3019 5 = true := by
  decide +kernel

theorem relations64 : Range (fun i => sol.relOk i = true) 2997 3024 :=
  ((Range.of_test relations_2997).append
    ((Range.of_test relations_3003).append
    (Range.of_test relations_3011))).append
    ((Range.of_test relations_3016).append
    ((Range.of_test relations_3017).append
    (Range.of_test relations_3019)))

end QED.FourLoop.LoopC.NumC.Solution
