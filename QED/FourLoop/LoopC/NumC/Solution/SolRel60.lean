/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 2848 to 2865
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_2848 : testFrom (sol.relOk) 2848 1 = true := by
  decide +kernel

theorem relations_2849 : testFrom (sol.relOk) 2849 8 = true := by
  decide +kernel

theorem relations_2857 : testFrom (sol.relOk) 2857 5 = true := by
  decide +kernel

theorem relations_2862 : testFrom (sol.relOk) 2862 4 = true := by
  decide +kernel

theorem relations60 : Range (fun i => sol.relOk i = true) 2848 2866 :=
  ((Range.of_test relations_2848).append
    (Range.of_test relations_2849)).append
    ((Range.of_test relations_2857).append
    (Range.of_test relations_2862))

end QED.FourLoop.LoopC.NumC.Solution
