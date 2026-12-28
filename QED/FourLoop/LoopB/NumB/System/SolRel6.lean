/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 622 to 660
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_622 : testFrom (sol.relOk) 622 7 = true := by
  decide +kernel

theorem relations_629 : testFrom (sol.relOk) 629 23 = true := by
  decide +kernel

theorem relations_652 : testFrom (sol.relOk) 652 6 = true := by
  decide +kernel

theorem relations_658 : testFrom (sol.relOk) 658 3 = true := by
  decide +kernel

theorem relations6 : Range (fun i => sol.relOk i = true) 622 661 :=
  ((Range.of_test relations_622).append
    (Range.of_test relations_629)).append
    ((Range.of_test relations_652).append
    (Range.of_test relations_658))

end QED.FourLoop.LoopB.NumB.System
