/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 2534 to 2573
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_2534 : testFrom (sol.relOk) 2534 19 = true := by
  decide +kernel

theorem relations_2553 : testFrom (sol.relOk) 2553 10 = true := by
  decide +kernel

theorem relations_2563 : testFrom (sol.relOk) 2563 5 = true := by
  decide +kernel

theorem relations_2568 : testFrom (sol.relOk) 2568 6 = true := by
  decide +kernel

theorem relations51 : Range (fun i => sol.relOk i = true) 2534 2574 :=
  ((Range.of_test relations_2534).append
    (Range.of_test relations_2553)).append
    ((Range.of_test relations_2563).append
    (Range.of_test relations_2568))

end QED.FourLoop.LoopC.NumC.Solution
