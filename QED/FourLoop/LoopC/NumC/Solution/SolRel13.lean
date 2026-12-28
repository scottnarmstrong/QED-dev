/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 791 to 810
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_791 : testFrom (sol.relOk) 791 8 = true := by
  decide +kernel

theorem relations_799 : testFrom (sol.relOk) 799 2 = true := by
  decide +kernel

theorem relations_801 : testFrom (sol.relOk) 801 5 = true := by
  decide +kernel

theorem relations_806 : testFrom (sol.relOk) 806 5 = true := by
  decide +kernel

theorem relations13 : Range (fun i => sol.relOk i = true) 791 811 :=
  ((Range.of_test relations_791).append
    (Range.of_test relations_799)).append
    ((Range.of_test relations_801).append
    (Range.of_test relations_806))

end QED.FourLoop.LoopC.NumC.Solution
