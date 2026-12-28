/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 1719 to 1799
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_1719 : testFrom (sol.relOk) 1719 6 = true := by
  decide +kernel

theorem relations_1725 : testFrom (sol.relOk) 1725 27 = true := by
  decide +kernel

theorem relations_1752 : testFrom (sol.relOk) 1752 32 = true := by
  decide +kernel

theorem relations_1784 : testFrom (sol.relOk) 1784 14 = true := by
  decide +kernel

theorem relations_1798 : testFrom (sol.relOk) 1798 2 = true := by
  decide +kernel

theorem relations32 : Range (fun i => sol.relOk i = true) 1719 1800 :=
  ((Range.of_test relations_1719).append
    (Range.of_test relations_1725)).append
    ((Range.of_test relations_1752).append
    ((Range.of_test relations_1784).append
    (Range.of_test relations_1798)))

end QED.FourLoop.LoopC.NumC.Solution
