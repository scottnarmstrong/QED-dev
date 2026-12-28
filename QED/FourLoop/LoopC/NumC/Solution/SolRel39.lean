/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 2050 to 2098
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_2050 : testFrom (sol.relOk) 2050 1 = true := by
  decide +kernel

theorem relations_2051 : testFrom (sol.relOk) 2051 32 = true := by
  decide +kernel

theorem relations_2083 : testFrom (sol.relOk) 2083 16 = true := by
  decide +kernel

theorem relations39 : Range (fun i => sol.relOk i = true) 2050 2099 :=
  (Range.of_test relations_2050).append
    ((Range.of_test relations_2051).append
    (Range.of_test relations_2083))

end QED.FourLoop.LoopC.NumC.Solution
