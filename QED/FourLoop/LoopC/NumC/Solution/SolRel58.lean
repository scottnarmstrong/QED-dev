/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 2789 to 2823
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_2789 : testFrom (sol.relOk) 2789 1 = true := by
  decide +kernel

theorem relations_2790 : testFrom (sol.relOk) 2790 25 = true := by
  decide +kernel

theorem relations_2815 : testFrom (sol.relOk) 2815 9 = true := by
  decide +kernel

theorem relations58 : Range (fun i => sol.relOk i = true) 2789 2824 :=
  (Range.of_test relations_2789).append
    ((Range.of_test relations_2790).append
    (Range.of_test relations_2815))

end QED.FourLoop.LoopC.NumC.Solution
