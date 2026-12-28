/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 3038 to 3075
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_3038 : testFrom (sol.relOk) 3038 10 = true := by
  decide +kernel

theorem relations_3048 : testFrom (sol.relOk) 3048 5 = true := by
  decide +kernel

theorem relations_3053 : testFrom (sol.relOk) 3053 23 = true := by
  decide +kernel

theorem relations60 : Range (fun i => sol.relOk i = true) 3038 3076 :=
  (Range.of_test relations_3038).append
    ((Range.of_test relations_3048).append
    (Range.of_test relations_3053))

end QED.FourLoop.LoopB.NumB.System
