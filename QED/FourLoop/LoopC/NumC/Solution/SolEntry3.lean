/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the expressions, for the numbers 1536 to 2047
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem entries_1536 : testFrom (sol.entryOk) 1536 128 = true := by
  decide +kernel

theorem entries_1664 : testFrom (sol.entryOk) 1664 128 = true := by
  decide +kernel

theorem entries_1792 : testFrom (sol.entryOk) 1792 128 = true := by
  decide +kernel

theorem entries_1920 : testFrom (sol.entryOk) 1920 128 = true := by
  decide +kernel

theorem entries3 : Range (fun i => sol.entryOk i = true) 1536 2048 :=
  ((Range.of_test entries_1536).append
    (Range.of_test entries_1664)).append
    ((Range.of_test entries_1792).append
    (Range.of_test entries_1920))

end QED.FourLoop.LoopC.NumC.Solution
