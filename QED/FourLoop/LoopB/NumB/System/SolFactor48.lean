/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the triangular factors, for the numbers 2975 to 2986
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem factors_2975 : testFrom (sol.factorOk) 2975 1 = true := by
  decide +kernel

theorem factors_2976 : testFrom (sol.factorOk) 2976 11 = true := by
  decide +kernel

theorem factors48 : Range (fun i => sol.factorOk i = true) 2975 2987 :=
  (Range.of_test factors_2975).append
    (Range.of_test factors_2976)

end QED.FourLoop.LoopB.NumB.System
