/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the triangular factors, for the numbers 3017 to 3027
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem factors_3017 : testFrom (sol.factorOk) 3017 1 = true := by
  decide +kernel

theorem factors_3018 : testFrom (sol.factorOk) 3018 10 = true := by
  decide +kernel

theorem factors51 : Range (fun i => sol.factorOk i = true) 3017 3028 :=
  (Range.of_test factors_3017).append
    (Range.of_test factors_3018)

end QED.FourLoop.LoopB.NumB.System
