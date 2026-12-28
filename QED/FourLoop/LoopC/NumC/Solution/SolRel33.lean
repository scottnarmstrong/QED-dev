/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 1800 to 1874
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_1800 : testFrom (sol.relOk) 1800 15 = true := by
  decide +kernel

theorem relations_1815 : testFrom (sol.relOk) 1815 23 = true := by
  decide +kernel

theorem relations_1838 : testFrom (sol.relOk) 1838 8 = true := by
  decide +kernel

theorem relations_1846 : testFrom (sol.relOk) 1846 29 = true := by
  decide +kernel

theorem relations33 : Range (fun i => sol.relOk i = true) 1800 1875 :=
  ((Range.of_test relations_1800).append
    (Range.of_test relations_1815)).append
    ((Range.of_test relations_1838).append
    (Range.of_test relations_1846))

end QED.FourLoop.LoopC.NumC.Solution
