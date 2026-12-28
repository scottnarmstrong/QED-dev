/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 410 to 513
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_410 : testFrom (sol.relOk) 410 27 = true := by
  decide +kernel

theorem relations_437 : testFrom (sol.relOk) 437 32 = true := by
  decide +kernel

theorem relations_469 : testFrom (sol.relOk) 469 26 = true := by
  decide +kernel

theorem relations_495 : testFrom (sol.relOk) 495 5 = true := by
  decide +kernel

theorem relations_500 : testFrom (sol.relOk) 500 14 = true := by
  decide +kernel

theorem relations5 : Range (fun i => sol.relOk i = true) 410 514 :=
  ((Range.of_test relations_410).append
    (Range.of_test relations_437)).append
    ((Range.of_test relations_469).append
    ((Range.of_test relations_495).append
    (Range.of_test relations_500)))

end QED.FourLoop.LoopC.NumC.Solution
