/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 3497 to 3502
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_3497 : testFrom (sol.relOk) 3497 1 = true := by
  decide +kernel

theorem relations_3498 : testFrom (sol.relOk) 3498 4 = true := by
  decide +kernel

theorem relations_3502 : testFrom (sol.relOk) 3502 1 = true := by
  decide +kernel

theorem relations79 : Range (fun i => sol.relOk i = true) 3497 3503 :=
  (Range.of_test relations_3497).append
    ((Range.of_test relations_3498).append
    (Range.of_test relations_3502))

end QED.FourLoop.LoopC.NumC.Solution
