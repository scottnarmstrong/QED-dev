/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 2100 to 2120
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_2100 : testFrom (sol.relOk) 2100 4 = true := by
  decide +kernel

theorem relations_2104 : testFrom (sol.relOk) 2104 7 = true := by
  decide +kernel

theorem relations_2111 : testFrom (sol.relOk) 2111 9 = true := by
  decide +kernel

theorem relations_2120 : testFrom (sol.relOk) 2120 1 = true := by
  decide +kernel

theorem relations41 : Range (fun i => sol.relOk i = true) 2100 2121 :=
  ((Range.of_test relations_2100).append
    (Range.of_test relations_2104)).append
    ((Range.of_test relations_2111).append
    (Range.of_test relations_2120))

end QED.FourLoop.LoopC.NumC.Solution
