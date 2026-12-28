/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 2574 to 2589
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_2574 : testFrom (sol.relOk) 2574 3 = true := by
  decide +kernel

theorem relations_2577 : testFrom (sol.relOk) 2577 4 = true := by
  decide +kernel

theorem relations_2581 : testFrom (sol.relOk) 2581 5 = true := by
  decide +kernel

theorem relations_2586 : testFrom (sol.relOk) 2586 3 = true := by
  decide +kernel

theorem relations_2589 : testFrom (sol.relOk) 2589 1 = true := by
  decide +kernel

theorem relations52 : Range (fun i => sol.relOk i = true) 2574 2590 :=
  ((Range.of_test relations_2574).append
    (Range.of_test relations_2577)).append
    ((Range.of_test relations_2581).append
    ((Range.of_test relations_2586).append
    (Range.of_test relations_2589)))

end QED.FourLoop.LoopC.NumC.Solution
