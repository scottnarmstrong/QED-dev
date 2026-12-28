/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 812 to 924
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_812 : testFrom (sol.relOk) 812 14 = true := by
  decide +kernel

theorem relations_826 : testFrom (sol.relOk) 826 18 = true := by
  decide +kernel

theorem relations_844 : testFrom (sol.relOk) 844 28 = true := by
  decide +kernel

theorem relations_872 : testFrom (sol.relOk) 872 32 = true := by
  decide +kernel

theorem relations_904 : testFrom (sol.relOk) 904 21 = true := by
  decide +kernel

theorem relations15 : Range (fun i => sol.relOk i = true) 812 925 :=
  ((Range.of_test relations_812).append
    (Range.of_test relations_826)).append
    ((Range.of_test relations_844).append
    ((Range.of_test relations_872).append
    (Range.of_test relations_904)))

end QED.FourLoop.LoopC.NumC.Solution
