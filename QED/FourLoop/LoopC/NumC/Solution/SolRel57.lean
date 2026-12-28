/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 2719 to 2788
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_2719 : testFrom (sol.relOk) 2719 14 = true := by
  decide +kernel

theorem relations_2733 : testFrom (sol.relOk) 2733 9 = true := by
  decide +kernel

theorem relations_2742 : testFrom (sol.relOk) 2742 18 = true := by
  decide +kernel

theorem relations_2760 : testFrom (sol.relOk) 2760 29 = true := by
  decide +kernel

theorem relations57 : Range (fun i => sol.relOk i = true) 2719 2789 :=
  ((Range.of_test relations_2719).append
    (Range.of_test relations_2733)).append
    ((Range.of_test relations_2742).append
    (Range.of_test relations_2760))

end QED.FourLoop.LoopC.NumC.Solution
