/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 764 to 835
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_764 : testFrom (sol.relOk) 764 21 = true := by
  decide +kernel

theorem relations_785 : testFrom (sol.relOk) 785 13 = true := by
  decide +kernel

theorem relations_798 : testFrom (sol.relOk) 798 11 = true := by
  decide +kernel

theorem relations_809 : testFrom (sol.relOk) 809 19 = true := by
  decide +kernel

theorem relations_828 : testFrom (sol.relOk) 828 8 = true := by
  decide +kernel

theorem relations8 : Range (fun i => sol.relOk i = true) 764 836 :=
  ((Range.of_test relations_764).append
    (Range.of_test relations_785)).append
    ((Range.of_test relations_798).append
    ((Range.of_test relations_809).append
    (Range.of_test relations_828)))

end QED.FourLoop.LoopB.NumB.System
