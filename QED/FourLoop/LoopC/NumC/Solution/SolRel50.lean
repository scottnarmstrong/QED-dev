/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 2499 to 2533
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_2499 : testFrom (sol.relOk) 2499 1 = true := by
  decide +kernel

theorem relations_2500 : testFrom (sol.relOk) 2500 8 = true := by
  decide +kernel

theorem relations_2508 : testFrom (sol.relOk) 2508 18 = true := by
  decide +kernel

theorem relations_2526 : testFrom (sol.relOk) 2526 1 = true := by
  decide +kernel

theorem relations_2527 : testFrom (sol.relOk) 2527 7 = true := by
  decide +kernel

theorem relations50 : Range (fun i => sol.relOk i = true) 2499 2534 :=
  ((Range.of_test relations_2499).append
    (Range.of_test relations_2500)).append
    ((Range.of_test relations_2508).append
    ((Range.of_test relations_2526).append
    (Range.of_test relations_2527)))

end QED.FourLoop.LoopC.NumC.Solution
