/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 2029 to 2049
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_2029 : testFrom (sol.relOk) 2029 4 = true := by
  decide +kernel

theorem relations_2033 : testFrom (sol.relOk) 2033 6 = true := by
  decide +kernel

theorem relations_2039 : testFrom (sol.relOk) 2039 5 = true := by
  decide +kernel

theorem relations_2044 : testFrom (sol.relOk) 2044 2 = true := by
  decide +kernel

theorem relations_2046 : testFrom (sol.relOk) 2046 4 = true := by
  decide +kernel

theorem relations38 : Range (fun i => sol.relOk i = true) 2029 2050 :=
  ((Range.of_test relations_2029).append
    (Range.of_test relations_2033)).append
    ((Range.of_test relations_2039).append
    ((Range.of_test relations_2044).append
    (Range.of_test relations_2046)))

end QED.FourLoop.LoopC.NumC.Solution
