/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 1078 to 1183
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_1078 : testFrom (sol.relOk) 1078 14 = true := by
  decide +kernel

theorem relations_1092 : testFrom (sol.relOk) 1092 24 = true := by
  decide +kernel

theorem relations_1116 : testFrom (sol.relOk) 1116 21 = true := by
  decide +kernel

theorem relations_1137 : testFrom (sol.relOk) 1137 32 = true := by
  decide +kernel

theorem relations_1169 : testFrom (sol.relOk) 1169 15 = true := by
  decide +kernel

theorem relations19 : Range (fun i => sol.relOk i = true) 1078 1184 :=
  ((Range.of_test relations_1078).append
    (Range.of_test relations_1092)).append
    ((Range.of_test relations_1116).append
    ((Range.of_test relations_1137).append
    (Range.of_test relations_1169)))

end QED.FourLoop.LoopC.NumC.Solution
