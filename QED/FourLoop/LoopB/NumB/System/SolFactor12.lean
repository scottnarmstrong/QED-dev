/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the triangular factors, for the numbers 2309 to 2465
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem factors_2309 : testFrom (sol.factorOk) 2309 64 = true := by
  decide +kernel

theorem factors_2373 : testFrom (sol.factorOk) 2373 64 = true := by
  decide +kernel

theorem factors_2437 : testFrom (sol.factorOk) 2437 9 = true := by
  decide +kernel

theorem factors_2446 : testFrom (sol.factorOk) 2446 20 = true := by
  decide +kernel

theorem factors12 : Range (fun i => sol.factorOk i = true) 2309 2466 :=
  ((Range.of_test factors_2309).append
    (Range.of_test factors_2373)).append
    ((Range.of_test factors_2437).append
    (Range.of_test factors_2446))

end QED.FourLoop.LoopB.NumB.System
