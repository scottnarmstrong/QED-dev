/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 2648 to 2668
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_2648 : testFrom (sol.relOk) 2648 7 = true := by
  decide +kernel

theorem relations_2655 : testFrom (sol.relOk) 2655 5 = true := by
  decide +kernel

theorem relations_2660 : testFrom (sol.relOk) 2660 5 = true := by
  decide +kernel

theorem relations_2665 : testFrom (sol.relOk) 2665 2 = true := by
  decide +kernel

theorem relations_2667 : testFrom (sol.relOk) 2667 2 = true := by
  decide +kernel

theorem relations54 : Range (fun i => sol.relOk i = true) 2648 2669 :=
  ((Range.of_test relations_2648).append
    (Range.of_test relations_2655)).append
    ((Range.of_test relations_2660).append
    ((Range.of_test relations_2665).append
    (Range.of_test relations_2667)))

end QED.FourLoop.LoopC.NumC.Solution
