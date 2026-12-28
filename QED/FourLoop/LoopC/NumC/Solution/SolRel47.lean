/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 2325 to 2380
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_2325 : testFrom (sol.relOk) 2325 5 = true := by
  decide +kernel

theorem relations_2330 : testFrom (sol.relOk) 2330 13 = true := by
  decide +kernel

theorem relations_2343 : testFrom (sol.relOk) 2343 26 = true := by
  decide +kernel

theorem relations_2369 : testFrom (sol.relOk) 2369 12 = true := by
  decide +kernel

theorem relations47 : Range (fun i => sol.relOk i = true) 2325 2381 :=
  ((Range.of_test relations_2325).append
    (Range.of_test relations_2330)).append
    ((Range.of_test relations_2343).append
    (Range.of_test relations_2369))

end QED.FourLoop.LoopC.NumC.Solution
