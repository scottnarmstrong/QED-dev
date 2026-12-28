/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the triangular factors, for the numbers 3036 to 3044
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem factors_3036 : testFrom (sol.factorOk) 3036 8 = true := by
  decide +kernel

theorem factors_3044 : testFrom (sol.factorOk) 3044 1 = true := by
  decide +kernel

theorem factors57 : Range (fun i => sol.factorOk i = true) 3036 3045 :=
  (Range.of_test factors_3036).append
    (Range.of_test factors_3044)

end QED.FourLoop.LoopB.NumB.System
