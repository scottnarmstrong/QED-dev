/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the expressions, for the numbers 2048 to 2559
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem entries_2048 : testFrom (sol.entryOk) 2048 128 = true := by
  decide +kernel

theorem entries_2176 : testFrom (sol.entryOk) 2176 128 = true := by
  decide +kernel

theorem entries_2304 : testFrom (sol.entryOk) 2304 128 = true := by
  decide +kernel

theorem entries_2432 : testFrom (sol.entryOk) 2432 128 = true := by
  decide +kernel

theorem entries4 : Range (fun i => sol.entryOk i = true) 2048 2560 :=
  ((Range.of_test entries_2048).append
    (Range.of_test entries_2176)).append
    ((Range.of_test entries_2304).append
    (Range.of_test entries_2432))

end QED.FourLoop.LoopC.NumC.Solution
