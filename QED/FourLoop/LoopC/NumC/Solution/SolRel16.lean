/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 925 to 1007
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_925 : testFrom (sol.relOk) 925 19 = true := by
  decide +kernel

theorem relations_944 : testFrom (sol.relOk) 944 32 = true := by
  decide +kernel

theorem relations_976 : testFrom (sol.relOk) 976 27 = true := by
  decide +kernel

theorem relations_1003 : testFrom (sol.relOk) 1003 5 = true := by
  decide +kernel

theorem relations16 : Range (fun i => sol.relOk i = true) 925 1008 :=
  ((Range.of_test relations_925).append
    (Range.of_test relations_944)).append
    ((Range.of_test relations_976).append
    (Range.of_test relations_1003))

end QED.FourLoop.LoopC.NumC.Solution
