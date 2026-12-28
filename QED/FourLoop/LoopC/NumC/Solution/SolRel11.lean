/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 757 to 789
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_757 : testFrom (sol.relOk) 757 14 = true := by
  decide +kernel

theorem relations_771 : testFrom (sol.relOk) 771 7 = true := by
  decide +kernel

theorem relations_778 : testFrom (sol.relOk) 778 7 = true := by
  decide +kernel

theorem relations_785 : testFrom (sol.relOk) 785 2 = true := by
  decide +kernel

theorem relations_787 : testFrom (sol.relOk) 787 3 = true := by
  decide +kernel

theorem relations11 : Range (fun i => sol.relOk i = true) 757 790 :=
  ((Range.of_test relations_757).append
    (Range.of_test relations_771)).append
    ((Range.of_test relations_778).append
    ((Range.of_test relations_785).append
    (Range.of_test relations_787)))

end QED.FourLoop.LoopC.NumC.Solution
