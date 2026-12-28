/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 3249 to 3293
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_3249 : testFrom (sol.relOk) 3249 18 = true := by
  decide +kernel

theorem relations_3267 : testFrom (sol.relOk) 3267 10 = true := by
  decide +kernel

theorem relations_3277 : testFrom (sol.relOk) 3277 7 = true := by
  decide +kernel

theorem relations_3284 : testFrom (sol.relOk) 3284 10 = true := by
  decide +kernel

theorem relations73 : Range (fun i => sol.relOk i = true) 3249 3294 :=
  ((Range.of_test relations_3249).append
    (Range.of_test relations_3267)).append
    ((Range.of_test relations_3277).append
    (Range.of_test relations_3284))

end QED.FourLoop.LoopC.NumC.Solution
