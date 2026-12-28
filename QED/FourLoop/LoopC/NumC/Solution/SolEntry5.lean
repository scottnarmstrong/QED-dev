/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the expressions, for the numbers 2560 to 3071
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem entries_2560 : testFrom (sol.entryOk) 2560 128 = true := by
  decide +kernel

theorem entries_2688 : testFrom (sol.entryOk) 2688 128 = true := by
  decide +kernel

theorem entries_2816 : testFrom (sol.entryOk) 2816 128 = true := by
  decide +kernel

theorem entries_2944 : testFrom (sol.entryOk) 2944 128 = true := by
  decide +kernel

theorem entries5 : Range (fun i => sol.entryOk i = true) 2560 3072 :=
  ((Range.of_test entries_2560).append
    (Range.of_test entries_2688)).append
    ((Range.of_test entries_2816).append
    (Range.of_test entries_2944))

end QED.FourLoop.LoopC.NumC.Solution
