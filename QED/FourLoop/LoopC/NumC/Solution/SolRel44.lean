/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 2240 to 2267
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_2240 : testFrom (sol.relOk) 2240 3 = true := by
  decide +kernel

theorem relations_2243 : testFrom (sol.relOk) 2243 2 = true := by
  decide +kernel

theorem relations_2245 : testFrom (sol.relOk) 2245 11 = true := by
  decide +kernel

theorem relations_2256 : testFrom (sol.relOk) 2256 12 = true := by
  decide +kernel

theorem relations44 : Range (fun i => sol.relOk i = true) 2240 2268 :=
  ((Range.of_test relations_2240).append
    (Range.of_test relations_2243)).append
    ((Range.of_test relations_2245).append
    (Range.of_test relations_2256))

end QED.FourLoop.LoopC.NumC.Solution
