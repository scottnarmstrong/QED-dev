/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 2820 to 2900
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_2820 : testFrom (sol.relOk) 2820 18 = true := by
  decide +kernel

theorem relations_2838 : testFrom (sol.relOk) 2838 25 = true := by
  decide +kernel

theorem relations_2863 : testFrom (sol.relOk) 2863 10 = true := by
  decide +kernel

theorem relations_2873 : testFrom (sol.relOk) 2873 28 = true := by
  decide +kernel

theorem relations56 : Range (fun i => sol.relOk i = true) 2820 2901 :=
  ((Range.of_test relations_2820).append
    (Range.of_test relations_2838)).append
    ((Range.of_test relations_2863).append
    (Range.of_test relations_2873))

end QED.FourLoop.LoopB.NumB.System
