/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 2761 to 2819
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_2761 : testFrom (sol.relOk) 2761 16 = true := by
  decide +kernel

theorem relations_2777 : testFrom (sol.relOk) 2777 9 = true := by
  decide +kernel

theorem relations_2786 : testFrom (sol.relOk) 2786 6 = true := by
  decide +kernel

theorem relations_2792 : testFrom (sol.relOk) 2792 21 = true := by
  decide +kernel

theorem relations_2813 : testFrom (sol.relOk) 2813 7 = true := by
  decide +kernel

theorem relations55 : Range (fun i => sol.relOk i = true) 2761 2820 :=
  ((Range.of_test relations_2761).append
    (Range.of_test relations_2777)).append
    ((Range.of_test relations_2786).append
    ((Range.of_test relations_2792).append
    (Range.of_test relations_2813)))

end QED.FourLoop.LoopB.NumB.System
