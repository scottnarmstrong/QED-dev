/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the triangular factors, for the numbers 2929 to 2935
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem factors_2929 : testFrom (sol.factorOk) 2929 1 = true := by
  decide +kernel

theorem factors_2930 : testFrom (sol.factorOk) 2930 6 = true := by
  decide +kernel

theorem factors39 : Range (fun i => sol.factorOk i = true) 2929 2936 :=
  (Range.of_test factors_2929).append
    (Range.of_test factors_2930)

end QED.FourLoop.LoopB.NumB.System
