/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 3339 to 3396
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_3339 : testFrom (sol.relOk) 3339 21 = true := by
  decide +kernel

theorem relations_3360 : testFrom (sol.relOk) 3360 5 = true := by
  decide +kernel

theorem relations_3365 : testFrom (sol.relOk) 3365 7 = true := by
  decide +kernel

theorem relations_3372 : testFrom (sol.relOk) 3372 17 = true := by
  decide +kernel

theorem relations_3389 : testFrom (sol.relOk) 3389 8 = true := by
  decide +kernel

theorem relations76 : Range (fun i => sol.relOk i = true) 3339 3397 :=
  ((Range.of_test relations_3339).append
    (Range.of_test relations_3360)).append
    ((Range.of_test relations_3365).append
    ((Range.of_test relations_3372).append
    (Range.of_test relations_3389)))

end QED.FourLoop.LoopC.NumC.Solution
