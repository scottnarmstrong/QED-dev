/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 3101 to 3135
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_3101 : testFrom (sol.relOk) 3101 13 = true := by
  decide +kernel

theorem relations_3114 : testFrom (sol.relOk) 3114 7 = true := by
  decide +kernel

theorem relations_3121 : testFrom (sol.relOk) 3121 7 = true := by
  decide +kernel

theorem relations_3128 : testFrom (sol.relOk) 3128 8 = true := by
  decide +kernel

theorem relations69 : Range (fun i => sol.relOk i = true) 3101 3136 :=
  ((Range.of_test relations_3101).append
    (Range.of_test relations_3114)).append
    ((Range.of_test relations_3121).append
    (Range.of_test relations_3128))

end QED.FourLoop.LoopC.NumC.Solution
