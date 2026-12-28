/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 328 to 409
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_328 : testFrom (sol.relOk) 328 29 = true := by
  decide +kernel

theorem relations_357 : testFrom (sol.relOk) 357 7 = true := by
  decide +kernel

theorem relations_364 : testFrom (sol.relOk) 364 18 = true := by
  decide +kernel

theorem relations_382 : testFrom (sol.relOk) 382 22 = true := by
  decide +kernel

theorem relations_404 : testFrom (sol.relOk) 404 6 = true := by
  decide +kernel

theorem relations4 : Range (fun i => sol.relOk i = true) 328 410 :=
  ((Range.of_test relations_328).append
    (Range.of_test relations_357)).append
    ((Range.of_test relations_364).append
    ((Range.of_test relations_382).append
    (Range.of_test relations_404)))

end QED.FourLoop.LoopC.NumC.Solution
