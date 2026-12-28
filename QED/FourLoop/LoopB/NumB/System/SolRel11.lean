/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 849 to 946
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_849 : testFrom (sol.relOk) 849 32 = true := by
  decide +kernel

theorem relations_881 : testFrom (sol.relOk) 881 27 = true := by
  decide +kernel

theorem relations_908 : testFrom (sol.relOk) 908 23 = true := by
  decide +kernel

theorem relations_931 : testFrom (sol.relOk) 931 6 = true := by
  decide +kernel

theorem relations_937 : testFrom (sol.relOk) 937 10 = true := by
  decide +kernel

theorem relations11 : Range (fun i => sol.relOk i = true) 849 947 :=
  ((Range.of_test relations_849).append
    (Range.of_test relations_881)).append
    ((Range.of_test relations_908).append
    ((Range.of_test relations_931).append
    (Range.of_test relations_937)))

end QED.FourLoop.LoopB.NumB.System
