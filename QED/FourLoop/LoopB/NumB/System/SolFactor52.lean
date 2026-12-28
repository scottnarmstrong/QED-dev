/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the triangular factors, for the numbers 3028 to 3029
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem factors_3028 : testFrom (sol.factorOk) 3028 1 = true := by
  decide +kernel

theorem factors_3029 : testFrom (sol.factorOk) 3029 1 = true := by
  decide +kernel

theorem factors52 : Range (fun i => sol.factorOk i = true) 3028 3030 :=
  (Range.of_test factors_3028).append
    (Range.of_test factors_3029)

end QED.FourLoop.LoopB.NumB.System
