/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 2159 to 2239
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_2159 : testFrom (sol.relOk) 2159 13 = true := by
  decide +kernel

theorem relations_2172 : testFrom (sol.relOk) 2172 32 = true := by
  decide +kernel

theorem relations_2204 : testFrom (sol.relOk) 2204 22 = true := by
  decide +kernel

theorem relations_2226 : testFrom (sol.relOk) 2226 6 = true := by
  decide +kernel

theorem relations_2232 : testFrom (sol.relOk) 2232 8 = true := by
  decide +kernel

theorem relations43 : Range (fun i => sol.relOk i = true) 2159 2240 :=
  ((Range.of_test relations_2159).append
    (Range.of_test relations_2172)).append
    ((Range.of_test relations_2204).append
    ((Range.of_test relations_2226).append
    (Range.of_test relations_2232)))

end QED.FourLoop.LoopC.NumC.Solution
