/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 2950 to 2996
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_2950 : testFrom (sol.relOk) 2950 12 = true := by
  decide +kernel

theorem relations_2962 : testFrom (sol.relOk) 2962 10 = true := by
  decide +kernel

theorem relations_2972 : testFrom (sol.relOk) 2972 2 = true := by
  decide +kernel

theorem relations_2974 : testFrom (sol.relOk) 2974 16 = true := by
  decide +kernel

theorem relations_2990 : testFrom (sol.relOk) 2990 7 = true := by
  decide +kernel

theorem relations63 : Range (fun i => sol.relOk i = true) 2950 2997 :=
  ((Range.of_test relations_2950).append
    (Range.of_test relations_2962)).append
    ((Range.of_test relations_2972).append
    ((Range.of_test relations_2974).append
    (Range.of_test relations_2990)))

end QED.FourLoop.LoopC.NumC.Solution
