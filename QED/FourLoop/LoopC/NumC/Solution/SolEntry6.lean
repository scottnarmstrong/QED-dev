/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the expressions, for the numbers 3072 to 3502
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem entries_3072 : testFrom (sol.entryOk) 3072 128 = true := by
  decide +kernel

theorem entries_3200 : testFrom (sol.entryOk) 3200 128 = true := by
  decide +kernel

theorem entries_3328 : testFrom (sol.entryOk) 3328 128 = true := by
  decide +kernel

theorem entries_3456 : testFrom (sol.entryOk) 3456 47 = true := by
  decide +kernel

theorem entries6 : Range (fun i => sol.entryOk i = true) 3072 3503 :=
  ((Range.of_test entries_3072).append
    (Range.of_test entries_3200)).append
    ((Range.of_test entries_3328).append
    (Range.of_test entries_3456))

end QED.FourLoop.LoopC.NumC.Solution
