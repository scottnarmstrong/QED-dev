/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 1285 to 1307
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_1285 : testFrom (sol.relOk) 1285 16 = true := by
  decide +kernel

theorem relations_1301 : testFrom (sol.relOk) 1301 4 = true := by
  decide +kernel

theorem relations_1305 : testFrom (sol.relOk) 1305 1 = true := by
  decide +kernel

theorem relations_1306 : testFrom (sol.relOk) 1306 2 = true := by
  decide +kernel

theorem relations25 : Range (fun i => sol.relOk i = true) 1285 1308 :=
  ((Range.of_test relations_1285).append
    (Range.of_test relations_1301)).append
    ((Range.of_test relations_1305).append
    (Range.of_test relations_1306))

end QED.FourLoop.LoopC.NumC.Solution
