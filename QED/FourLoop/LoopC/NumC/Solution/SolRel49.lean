/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 2454 to 2498
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_2454 : testFrom (sol.relOk) 2454 1 = true := by
  decide +kernel

theorem relations_2455 : testFrom (sol.relOk) 2455 13 = true := by
  decide +kernel

theorem relations_2468 : testFrom (sol.relOk) 2468 22 = true := by
  decide +kernel

theorem relations_2490 : testFrom (sol.relOk) 2490 9 = true := by
  decide +kernel

theorem relations49 : Range (fun i => sol.relOk i = true) 2454 2499 :=
  ((Range.of_test relations_2454).append
    (Range.of_test relations_2455)).append
    ((Range.of_test relations_2468).append
    (Range.of_test relations_2490))

end QED.FourLoop.LoopC.NumC.Solution
