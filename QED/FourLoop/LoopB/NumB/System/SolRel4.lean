/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 474 to 607
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_474 : testFrom (sol.relOk) 474 15 = true := by
  decide +kernel

theorem relations_489 : testFrom (sol.relOk) 489 32 = true := by
  decide +kernel

theorem relations_521 : testFrom (sol.relOk) 521 32 = true := by
  decide +kernel

theorem relations_553 : testFrom (sol.relOk) 553 32 = true := by
  decide +kernel

theorem relations_585 : testFrom (sol.relOk) 585 23 = true := by
  decide +kernel

theorem relations4 : Range (fun i => sol.relOk i = true) 474 608 :=
  ((Range.of_test relations_474).append
    (Range.of_test relations_489)).append
    ((Range.of_test relations_521).append
    ((Range.of_test relations_553).append
    (Range.of_test relations_585)))

end QED.FourLoop.LoopB.NumB.System
