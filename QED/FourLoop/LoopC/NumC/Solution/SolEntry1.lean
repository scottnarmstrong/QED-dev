/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the expressions, for the numbers 512 to 1023
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem entries_512 : testFrom (sol.entryOk) 512 128 = true := by
  decide +kernel

theorem entries_640 : testFrom (sol.entryOk) 640 128 = true := by
  decide +kernel

theorem entries_768 : testFrom (sol.entryOk) 768 128 = true := by
  decide +kernel

theorem entries_896 : testFrom (sol.entryOk) 896 128 = true := by
  decide +kernel

theorem entries1 : Range (fun i => sol.entryOk i = true) 512 1024 :=
  ((Range.of_test entries_512).append
    (Range.of_test entries_640)).append
    ((Range.of_test entries_768).append
    (Range.of_test entries_896))

end QED.FourLoop.LoopC.NumC.Solution
