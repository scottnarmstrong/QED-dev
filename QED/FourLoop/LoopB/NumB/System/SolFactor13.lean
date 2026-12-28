/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the triangular factors, for the numbers 2466 to 2568
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem factors_2466 : testFrom (sol.factorOk) 2466 25 = true := by
  decide +kernel

theorem factors_2491 : testFrom (sol.factorOk) 2491 47 = true := by
  decide +kernel

theorem factors_2538 : testFrom (sol.factorOk) 2538 18 = true := by
  decide +kernel

theorem factors_2556 : testFrom (sol.factorOk) 2556 13 = true := by
  decide +kernel

theorem factors13 : Range (fun i => sol.factorOk i = true) 2466 2569 :=
  ((Range.of_test factors_2466).append
    (Range.of_test factors_2491)).append
    ((Range.of_test factors_2538).append
    (Range.of_test factors_2556))

end QED.FourLoop.LoopB.NumB.System
