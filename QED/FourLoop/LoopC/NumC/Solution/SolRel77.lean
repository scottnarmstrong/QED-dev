/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 3397 to 3437
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_3397 : testFrom (sol.relOk) 3397 8 = true := by
  decide +kernel

theorem relations_3405 : testFrom (sol.relOk) 3405 4 = true := by
  decide +kernel

theorem relations_3409 : testFrom (sol.relOk) 3409 11 = true := by
  decide +kernel

theorem relations_3420 : testFrom (sol.relOk) 3420 17 = true := by
  decide +kernel

theorem relations_3437 : testFrom (sol.relOk) 3437 1 = true := by
  decide +kernel

theorem relations77 : Range (fun i => sol.relOk i = true) 3397 3438 :=
  ((Range.of_test relations_3397).append
    (Range.of_test relations_3405)).append
    ((Range.of_test relations_3409).append
    ((Range.of_test relations_3420).append
    (Range.of_test relations_3437)))

end QED.FourLoop.LoopC.NumC.Solution
