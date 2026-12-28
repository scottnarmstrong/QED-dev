/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 661 to 763
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_661 : testFrom (sol.relOk) 661 1 = true := by
  decide +kernel

theorem relations_662 : testFrom (sol.relOk) 662 32 = true := by
  decide +kernel

theorem relations_694 : testFrom (sol.relOk) 694 32 = true := by
  decide +kernel

theorem relations_726 : testFrom (sol.relOk) 726 32 = true := by
  decide +kernel

theorem relations_758 : testFrom (sol.relOk) 758 6 = true := by
  decide +kernel

theorem relations7 : Range (fun i => sol.relOk i = true) 661 764 :=
  ((Range.of_test relations_661).append
    (Range.of_test relations_662)).append
    ((Range.of_test relations_694).append
    ((Range.of_test relations_726).append
    (Range.of_test relations_758)))

end QED.FourLoop.LoopB.NumB.System
