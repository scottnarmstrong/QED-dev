/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 2590 to 2647
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_2590 : testFrom (sol.relOk) 2590 18 = true := by
  decide +kernel

theorem relations_2608 : testFrom (sol.relOk) 2608 16 = true := by
  decide +kernel

theorem relations_2624 : testFrom (sol.relOk) 2624 5 = true := by
  decide +kernel

theorem relations_2629 : testFrom (sol.relOk) 2629 9 = true := by
  decide +kernel

theorem relations_2638 : testFrom (sol.relOk) 2638 10 = true := by
  decide +kernel

theorem relations53 : Range (fun i => sol.relOk i = true) 2590 2648 :=
  ((Range.of_test relations_2590).append
    (Range.of_test relations_2608)).append
    ((Range.of_test relations_2624).append
    ((Range.of_test relations_2629).append
    (Range.of_test relations_2638)))

end QED.FourLoop.LoopC.NumC.Solution
