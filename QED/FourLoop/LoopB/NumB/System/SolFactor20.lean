/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the triangular factors, for the numbers 2652 to 2697
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem factors_2652 : testFrom (sol.factorOk) 2652 21 = true := by
  decide +kernel

theorem factors_2673 : testFrom (sol.factorOk) 2673 10 = true := by
  decide +kernel

theorem factors_2683 : testFrom (sol.factorOk) 2683 7 = true := by
  decide +kernel

theorem factors_2690 : testFrom (sol.factorOk) 2690 8 = true := by
  decide +kernel

theorem factors20 : Range (fun i => sol.factorOk i = true) 2652 2698 :=
  ((Range.of_test factors_2652).append
    (Range.of_test factors_2673)).append
    ((Range.of_test factors_2683).append
    (Range.of_test factors_2690))

end QED.FourLoop.LoopB.NumB.System
