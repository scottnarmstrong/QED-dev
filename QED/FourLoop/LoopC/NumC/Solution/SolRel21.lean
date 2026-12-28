/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 1257 to 1258
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_1257 : testFrom (sol.relOk) 1257 1 = true := by
  decide +kernel

theorem relations_1258 : testFrom (sol.relOk) 1258 1 = true := by
  decide +kernel

theorem relations21 : Range (fun i => sol.relOk i = true) 1257 1259 :=
  (Range.of_test relations_1257).append
    (Range.of_test relations_1258)

end QED.FourLoop.LoopC.NumC.Solution
