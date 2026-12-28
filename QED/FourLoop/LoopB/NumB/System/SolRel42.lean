/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 2359 to 2430
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_2359 : testFrom (sol.relOk) 2359 13 = true := by
  decide +kernel

theorem relations_2372 : testFrom (sol.relOk) 2372 23 = true := by
  decide +kernel

theorem relations_2395 : testFrom (sol.relOk) 2395 14 = true := by
  decide +kernel

theorem relations_2409 : testFrom (sol.relOk) 2409 22 = true := by
  decide +kernel

theorem relations42 : Range (fun i => sol.relOk i = true) 2359 2431 :=
  ((Range.of_test relations_2359).append
    (Range.of_test relations_2372)).append
    ((Range.of_test relations_2395).append
    (Range.of_test relations_2409))

end QED.FourLoop.LoopB.NumB.System
