/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 612 to 756
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_612 : testFrom (sol.relOk) 612 15 = true := by
  decide +kernel

theorem relations_627 : testFrom (sol.relOk) 627 32 = true := by
  decide +kernel

theorem relations_659 : testFrom (sol.relOk) 659 32 = true := by
  decide +kernel

theorem relations_691 : testFrom (sol.relOk) 691 32 = true := by
  decide +kernel

theorem relations_723 : testFrom (sol.relOk) 723 32 = true := by
  decide +kernel

theorem relations_755 : testFrom (sol.relOk) 755 2 = true := by
  decide +kernel

theorem relations10 : Range (fun i => sol.relOk i = true) 612 757 :=
  ((Range.of_test relations_612).append
    ((Range.of_test relations_627).append
    (Range.of_test relations_659))).append
    ((Range.of_test relations_691).append
    ((Range.of_test relations_723).append
    (Range.of_test relations_755)))

end QED.FourLoop.LoopC.NumC.Solution
