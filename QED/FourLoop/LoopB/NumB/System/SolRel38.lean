/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 2038 to 2137
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_2038 : testFrom (sol.relOk) 2038 7 = true := by
  decide +kernel

theorem relations_2045 : testFrom (sol.relOk) 2045 32 = true := by
  decide +kernel

theorem relations_2077 : testFrom (sol.relOk) 2077 20 = true := by
  decide +kernel

theorem relations_2097 : testFrom (sol.relOk) 2097 32 = true := by
  decide +kernel

theorem relations_2129 : testFrom (sol.relOk) 2129 9 = true := by
  decide +kernel

theorem relations38 : Range (fun i => sol.relOk i = true) 2038 2138 :=
  ((Range.of_test relations_2038).append
    (Range.of_test relations_2045)).append
    ((Range.of_test relations_2077).append
    ((Range.of_test relations_2097).append
    (Range.of_test relations_2129)))

end QED.FourLoop.LoopB.NumB.System
