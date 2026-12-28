/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the expressions, for the numbers 0 to 511
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem entries_0 : testFrom (sol.entryOk) 0 128 = true := by
  decide +kernel

theorem entries_128 : testFrom (sol.entryOk) 128 128 = true := by
  decide +kernel

theorem entries_256 : testFrom (sol.entryOk) 256 128 = true := by
  decide +kernel

theorem entries_384 : testFrom (sol.entryOk) 384 128 = true := by
  decide +kernel

theorem entries0 : Range (fun i => sol.entryOk i = true) 0 512 :=
  ((Range.of_test entries_0).append
    (Range.of_test entries_128)).append
    ((Range.of_test entries_256).append
    (Range.of_test entries_384))

end QED.FourLoop.LoopC.NumC.Solution
