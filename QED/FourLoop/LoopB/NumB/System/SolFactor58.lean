/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the triangular factors, for the numbers 3045 to 3050
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem factors_3045 : testFrom (sol.factorOk) 3045 1 = true := by
  decide +kernel

theorem factors_3046 : testFrom (sol.factorOk) 3046 5 = true := by
  decide +kernel

theorem factors58 : Range (fun i => sol.factorOk i = true) 3045 3051 :=
  (Range.of_test factors_3045).append
    (Range.of_test factors_3046)

end QED.FourLoop.LoopB.NumB.System
