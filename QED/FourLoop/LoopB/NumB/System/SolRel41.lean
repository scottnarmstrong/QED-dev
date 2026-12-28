/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 2271 to 2358
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_2271 : testFrom (sol.relOk) 2271 32 = true := by
  decide +kernel

theorem relations_2303 : testFrom (sol.relOk) 2303 29 = true := by
  decide +kernel

theorem relations_2332 : testFrom (sol.relOk) 2332 14 = true := by
  decide +kernel

theorem relations_2346 : testFrom (sol.relOk) 2346 10 = true := by
  decide +kernel

theorem relations_2356 : testFrom (sol.relOk) 2356 3 = true := by
  decide +kernel

theorem relations41 : Range (fun i => sol.relOk i = true) 2271 2359 :=
  ((Range.of_test relations_2271).append
    (Range.of_test relations_2303)).append
    ((Range.of_test relations_2332).append
    ((Range.of_test relations_2346).append
    (Range.of_test relations_2356)))

end QED.FourLoop.LoopB.NumB.System
