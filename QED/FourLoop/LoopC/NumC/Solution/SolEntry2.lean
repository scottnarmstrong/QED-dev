/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the expressions, for the numbers 1024 to 1535
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem entries_1024 : testFrom (sol.entryOk) 1024 128 = true := by
  decide +kernel

theorem entries_1152 : testFrom (sol.entryOk) 1152 128 = true := by
  decide +kernel

theorem entries_1280 : testFrom (sol.entryOk) 1280 128 = true := by
  decide +kernel

theorem entries_1408 : testFrom (sol.entryOk) 1408 128 = true := by
  decide +kernel

theorem entries2 : Range (fun i => sol.entryOk i = true) 1024 1536 :=
  ((Range.of_test entries_1024).append
    (Range.of_test entries_1152)).append
    ((Range.of_test entries_1280).append
    (Range.of_test entries_1408))

end QED.FourLoop.LoopC.NumC.Solution
