/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 3028 to 3074
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_3028 : testFrom (sol.relOk) 3028 3 = true := by
  decide +kernel

theorem relations_3031 : testFrom (sol.relOk) 3031 3 = true := by
  decide +kernel

theorem relations_3034 : testFrom (sol.relOk) 3034 12 = true := by
  decide +kernel

theorem relations_3046 : testFrom (sol.relOk) 3046 17 = true := by
  decide +kernel

theorem relations_3063 : testFrom (sol.relOk) 3063 12 = true := by
  decide +kernel

theorem relations67 : Range (fun i => sol.relOk i = true) 3028 3075 :=
  ((Range.of_test relations_3028).append
    (Range.of_test relations_3031)).append
    ((Range.of_test relations_3034).append
    ((Range.of_test relations_3046).append
    (Range.of_test relations_3063)))

end QED.FourLoop.LoopC.NumC.Solution
