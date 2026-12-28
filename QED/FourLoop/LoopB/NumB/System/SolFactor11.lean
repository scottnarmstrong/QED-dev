/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the triangular factors, for the numbers 2099 to 2308
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem factors_2099 : testFrom (sol.factorOk) 2099 64 = true := by
  decide +kernel

theorem factors_2163 : testFrom (sol.factorOk) 2163 38 = true := by
  decide +kernel

theorem factors_2201 : testFrom (sol.factorOk) 2201 44 = true := by
  decide +kernel

theorem factors_2245 : testFrom (sol.factorOk) 2245 64 = true := by
  decide +kernel

theorem factors11 : Range (fun i => sol.factorOk i = true) 2099 2309 :=
  ((Range.of_test factors_2099).append
    (Range.of_test factors_2163)).append
    ((Range.of_test factors_2201).append
    (Range.of_test factors_2245))

end QED.FourLoop.LoopB.NumB.System
