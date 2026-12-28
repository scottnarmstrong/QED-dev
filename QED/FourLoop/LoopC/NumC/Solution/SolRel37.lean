/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 1970 to 2028
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_1970 : testFrom (sol.relOk) 1970 14 = true := by
  decide +kernel

theorem relations_1984 : testFrom (sol.relOk) 1984 15 = true := by
  decide +kernel

theorem relations_1999 : testFrom (sol.relOk) 1999 3 = true := by
  decide +kernel

theorem relations_2002 : testFrom (sol.relOk) 2002 20 = true := by
  decide +kernel

theorem relations_2022 : testFrom (sol.relOk) 2022 7 = true := by
  decide +kernel

theorem relations37 : Range (fun i => sol.relOk i = true) 1970 2029 :=
  ((Range.of_test relations_1970).append
    (Range.of_test relations_1984)).append
    ((Range.of_test relations_1999).append
    ((Range.of_test relations_2002).append
    (Range.of_test relations_2022)))

end QED.FourLoop.LoopC.NumC.Solution
