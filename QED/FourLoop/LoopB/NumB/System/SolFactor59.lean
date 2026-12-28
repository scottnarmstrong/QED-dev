/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the triangular factors, for the numbers 3051 to 3053
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem factors_3051 : testFrom (sol.factorOk) 3051 2 = true := by
  decide +kernel

theorem factors_3053 : testFrom (sol.factorOk) 3053 1 = true := by
  decide +kernel

theorem factors59 : Range (fun i => sol.factorOk i = true) 3051 3054 :=
  (Range.of_test factors_3051).append
    (Range.of_test factors_3053)

end QED.FourLoop.LoopB.NumB.System
