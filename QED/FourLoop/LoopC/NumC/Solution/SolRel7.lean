/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 554 to 601
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_554 : testFrom (sol.relOk) 554 7 = true := by
  decide +kernel

theorem relations_561 : testFrom (sol.relOk) 561 19 = true := by
  decide +kernel

theorem relations_580 : testFrom (sol.relOk) 580 1 = true := by
  decide +kernel

theorem relations_581 : testFrom (sol.relOk) 581 15 = true := by
  decide +kernel

theorem relations_596 : testFrom (sol.relOk) 596 6 = true := by
  decide +kernel

theorem relations7 : Range (fun i => sol.relOk i = true) 554 602 :=
  ((Range.of_test relations_554).append
    (Range.of_test relations_561)).append
    ((Range.of_test relations_580).append
    ((Range.of_test relations_581).append
    (Range.of_test relations_596)))

end QED.FourLoop.LoopC.NumC.Solution
