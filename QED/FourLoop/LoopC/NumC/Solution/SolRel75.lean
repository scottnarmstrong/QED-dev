/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 3295 to 3338
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_3295 : testFrom (sol.relOk) 3295 15 = true := by
  decide +kernel

theorem relations_3310 : testFrom (sol.relOk) 3310 8 = true := by
  decide +kernel

theorem relations_3318 : testFrom (sol.relOk) 3318 9 = true := by
  decide +kernel

theorem relations_3327 : testFrom (sol.relOk) 3327 4 = true := by
  decide +kernel

theorem relations_3331 : testFrom (sol.relOk) 3331 8 = true := by
  decide +kernel

theorem relations75 : Range (fun i => sol.relOk i = true) 3295 3339 :=
  ((Range.of_test relations_3295).append
    (Range.of_test relations_3310)).append
    ((Range.of_test relations_3318).append
    ((Range.of_test relations_3327).append
    (Range.of_test relations_3331)))

end QED.FourLoop.LoopC.NumC.Solution
