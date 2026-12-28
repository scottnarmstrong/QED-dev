/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 1009 to 1077
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_1009 : testFrom (sol.relOk) 1009 30 = true := by
  decide +kernel

theorem relations_1039 : testFrom (sol.relOk) 1039 2 = true := by
  decide +kernel

theorem relations_1041 : testFrom (sol.relOk) 1041 12 = true := by
  decide +kernel

theorem relations_1053 : testFrom (sol.relOk) 1053 17 = true := by
  decide +kernel

theorem relations_1070 : testFrom (sol.relOk) 1070 8 = true := by
  decide +kernel

theorem relations18 : Range (fun i => sol.relOk i = true) 1009 1078 :=
  ((Range.of_test relations_1009).append
    (Range.of_test relations_1039)).append
    ((Range.of_test relations_1041).append
    ((Range.of_test relations_1053).append
    (Range.of_test relations_1070)))

end QED.FourLoop.LoopC.NumC.Solution
