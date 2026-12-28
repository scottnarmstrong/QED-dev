/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the triangular factors, for the numbers 2909 to 2928
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem factors_2909 : testFrom (sol.factorOk) 2909 16 = true := by
  decide +kernel

theorem factors_2925 : testFrom (sol.factorOk) 2925 1 = true := by
  decide +kernel

theorem factors_2926 : testFrom (sol.factorOk) 2926 3 = true := by
  decide +kernel

theorem factors38 : Range (fun i => sol.factorOk i = true) 2909 2929 :=
  (Range.of_test factors_2909).append
    ((Range.of_test factors_2925).append
    (Range.of_test factors_2926))

end QED.FourLoop.LoopB.NumB.System
