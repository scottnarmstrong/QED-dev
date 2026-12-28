/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 947 to 1035
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_947 : testFrom (sol.relOk) 947 22 = true := by
  decide +kernel

theorem relations_969 : testFrom (sol.relOk) 969 1 = true := by
  decide +kernel

theorem relations_970 : testFrom (sol.relOk) 970 19 = true := by
  decide +kernel

theorem relations_989 : testFrom (sol.relOk) 989 17 = true := by
  decide +kernel

theorem relations_1006 : testFrom (sol.relOk) 1006 30 = true := by
  decide +kernel

theorem relations12 : Range (fun i => sol.relOk i = true) 947 1036 :=
  ((Range.of_test relations_947).append
    (Range.of_test relations_969)).append
    ((Range.of_test relations_970).append
    ((Range.of_test relations_989).append
    (Range.of_test relations_1006)))

end QED.FourLoop.LoopB.NumB.System
