/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 1184 to 1256
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_1184 : testFrom (sol.relOk) 1184 32 = true := by
  decide +kernel

theorem relations_1216 : testFrom (sol.relOk) 1216 32 = true := by
  decide +kernel

theorem relations_1248 : testFrom (sol.relOk) 1248 6 = true := by
  decide +kernel

theorem relations_1254 : testFrom (sol.relOk) 1254 3 = true := by
  decide +kernel

theorem relations20 : Range (fun i => sol.relOk i = true) 1184 1257 :=
  ((Range.of_test relations_1184).append
    (Range.of_test relations_1216)).append
    ((Range.of_test relations_1248).append
    (Range.of_test relations_1254))

end QED.FourLoop.LoopC.NumC.Solution
