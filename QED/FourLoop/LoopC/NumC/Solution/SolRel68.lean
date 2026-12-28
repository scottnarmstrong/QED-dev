/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 3075 to 3100
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_3075 : testFrom (sol.relOk) 3075 8 = true := by
  decide +kernel

theorem relations_3083 : testFrom (sol.relOk) 3083 7 = true := by
  decide +kernel

theorem relations_3090 : testFrom (sol.relOk) 3090 3 = true := by
  decide +kernel

theorem relations_3093 : testFrom (sol.relOk) 3093 3 = true := by
  decide +kernel

theorem relations_3096 : testFrom (sol.relOk) 3096 5 = true := by
  decide +kernel

theorem relations68 : Range (fun i => sol.relOk i = true) 3075 3101 :=
  ((Range.of_test relations_3075).append
    (Range.of_test relations_3083)).append
    ((Range.of_test relations_3090).append
    ((Range.of_test relations_3093).append
    (Range.of_test relations_3096)))

end QED.FourLoop.LoopC.NumC.Solution
