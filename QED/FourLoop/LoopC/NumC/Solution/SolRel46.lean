/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 2269 to 2324
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_2269 : testFrom (sol.relOk) 2269 3 = true := by
  decide +kernel

theorem relations_2272 : testFrom (sol.relOk) 2272 1 = true := by
  decide +kernel

theorem relations_2273 : testFrom (sol.relOk) 2273 15 = true := by
  decide +kernel

theorem relations_2288 : testFrom (sol.relOk) 2288 23 = true := by
  decide +kernel

theorem relations_2311 : testFrom (sol.relOk) 2311 14 = true := by
  decide +kernel

theorem relations46 : Range (fun i => sol.relOk i = true) 2269 2325 :=
  ((Range.of_test relations_2269).append
    (Range.of_test relations_2272)).append
    ((Range.of_test relations_2273).append
    ((Range.of_test relations_2288).append
    (Range.of_test relations_2311)))

end QED.FourLoop.LoopC.NumC.Solution
