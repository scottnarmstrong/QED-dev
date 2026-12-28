/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 514 to 553
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_514 : testFrom (sol.relOk) 514 15 = true := by
  decide +kernel

theorem relations_529 : testFrom (sol.relOk) 529 9 = true := by
  decide +kernel

theorem relations_538 : testFrom (sol.relOk) 538 9 = true := by
  decide +kernel

theorem relations_547 : testFrom (sol.relOk) 547 6 = true := by
  decide +kernel

theorem relations_553 : testFrom (sol.relOk) 553 1 = true := by
  decide +kernel

theorem relations6 : Range (fun i => sol.relOk i = true) 514 554 :=
  ((Range.of_test relations_514).append
    (Range.of_test relations_529)).append
    ((Range.of_test relations_538).append
    ((Range.of_test relations_547).append
    (Range.of_test relations_553)))

end QED.FourLoop.LoopC.NumC.Solution
