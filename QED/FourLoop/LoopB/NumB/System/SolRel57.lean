/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 2901 to 2945
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_2901 : testFrom (sol.relOk) 2901 6 = true := by
  decide +kernel

theorem relations_2907 : testFrom (sol.relOk) 2907 8 = true := by
  decide +kernel

theorem relations_2915 : testFrom (sol.relOk) 2915 14 = true := by
  decide +kernel

theorem relations_2929 : testFrom (sol.relOk) 2929 10 = true := by
  decide +kernel

theorem relations_2939 : testFrom (sol.relOk) 2939 7 = true := by
  decide +kernel

theorem relations57 : Range (fun i => sol.relOk i = true) 2901 2946 :=
  ((Range.of_test relations_2901).append
    (Range.of_test relations_2907)).append
    ((Range.of_test relations_2915).append
    ((Range.of_test relations_2929).append
    (Range.of_test relations_2939)))

end QED.FourLoop.LoopB.NumB.System
