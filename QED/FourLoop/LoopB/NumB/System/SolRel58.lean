/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 2946 to 2985
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_2946 : testFrom (sol.relOk) 2946 12 = true := by
  decide +kernel

theorem relations_2958 : testFrom (sol.relOk) 2958 13 = true := by
  decide +kernel

theorem relations_2971 : testFrom (sol.relOk) 2971 3 = true := by
  decide +kernel

theorem relations_2974 : testFrom (sol.relOk) 2974 1 = true := by
  decide +kernel

theorem relations_2975 : testFrom (sol.relOk) 2975 11 = true := by
  decide +kernel

theorem relations58 : Range (fun i => sol.relOk i = true) 2946 2986 :=
  ((Range.of_test relations_2946).append
    (Range.of_test relations_2958)).append
    ((Range.of_test relations_2971).append
    ((Range.of_test relations_2974).append
    (Range.of_test relations_2975)))

end QED.FourLoop.LoopB.NumB.System
