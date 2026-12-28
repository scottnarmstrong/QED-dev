/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 2431 to 2475
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_2431 : testFrom (sol.relOk) 2431 9 = true := by
  decide +kernel

theorem relations_2440 : testFrom (sol.relOk) 2440 5 = true := by
  decide +kernel

theorem relations_2445 : testFrom (sol.relOk) 2445 11 = true := by
  decide +kernel

theorem relations_2456 : testFrom (sol.relOk) 2456 9 = true := by
  decide +kernel

theorem relations_2465 : testFrom (sol.relOk) 2465 11 = true := by
  decide +kernel

theorem relations43 : Range (fun i => sol.relOk i = true) 2431 2476 :=
  ((Range.of_test relations_2431).append
    (Range.of_test relations_2440)).append
    ((Range.of_test relations_2445).append
    ((Range.of_test relations_2456).append
    (Range.of_test relations_2465)))

end QED.FourLoop.LoopB.NumB.System
