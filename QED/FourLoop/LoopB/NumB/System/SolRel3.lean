/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 337 to 473
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_337 : testFrom (sol.relOk) 337 32 = true := by
  decide +kernel

theorem relations_369 : testFrom (sol.relOk) 369 32 = true := by
  decide +kernel

theorem relations_401 : testFrom (sol.relOk) 401 31 = true := by
  decide +kernel

theorem relations_432 : testFrom (sol.relOk) 432 32 = true := by
  decide +kernel

theorem relations_464 : testFrom (sol.relOk) 464 10 = true := by
  decide +kernel

theorem relations3 : Range (fun i => sol.relOk i = true) 337 474 :=
  ((Range.of_test relations_337).append
    (Range.of_test relations_369)).append
    ((Range.of_test relations_401).append
    ((Range.of_test relations_432).append
    (Range.of_test relations_464)))

end QED.FourLoop.LoopB.NumB.System
