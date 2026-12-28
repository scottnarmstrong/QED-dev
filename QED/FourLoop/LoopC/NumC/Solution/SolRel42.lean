/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 2121 to 2158
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_2121 : testFrom (sol.relOk) 2121 1 = true := by
  decide +kernel

theorem relations_2122 : testFrom (sol.relOk) 2122 10 = true := by
  decide +kernel

theorem relations_2132 : testFrom (sol.relOk) 2132 16 = true := by
  decide +kernel

theorem relations_2148 : testFrom (sol.relOk) 2148 11 = true := by
  decide +kernel

theorem relations42 : Range (fun i => sol.relOk i = true) 2121 2159 :=
  ((Range.of_test relations_2121).append
    (Range.of_test relations_2122)).append
    ((Range.of_test relations_2132).append
    (Range.of_test relations_2148))

end QED.FourLoop.LoopC.NumC.Solution
