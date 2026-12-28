/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 2561 to 2600
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_2561 : testFrom (sol.relOk) 2561 1 = true := by
  decide +kernel

theorem relations_2562 : testFrom (sol.relOk) 2562 1 = true := by
  decide +kernel

theorem relations_2563 : testFrom (sol.relOk) 2563 28 = true := by
  decide +kernel

theorem relations_2591 : testFrom (sol.relOk) 2591 8 = true := by
  decide +kernel

theorem relations_2599 : testFrom (sol.relOk) 2599 1 = true := by
  decide +kernel

theorem relations_2600 : testFrom (sol.relOk) 2600 1 = true := by
  decide +kernel

theorem relations46 : Range (fun i => sol.relOk i = true) 2561 2601 :=
  ((Range.of_test relations_2561).append
    ((Range.of_test relations_2562).append
    (Range.of_test relations_2563))).append
    ((Range.of_test relations_2591).append
    ((Range.of_test relations_2599).append
    (Range.of_test relations_2600)))

end QED.FourLoop.LoopB.NumB.System
