/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the triangular factors, for the numbers 2569 to 2622
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem factors_2569 : testFrom (sol.factorOk) 2569 30 = true := by
  decide +kernel

theorem factors_2599 : testFrom (sol.factorOk) 2599 19 = true := by
  decide +kernel

theorem factors_2618 : testFrom (sol.factorOk) 2618 3 = true := by
  decide +kernel

theorem factors_2621 : testFrom (sol.factorOk) 2621 1 = true := by
  decide +kernel

theorem factors_2622 : testFrom (sol.factorOk) 2622 1 = true := by
  decide +kernel

theorem factors14 : Range (fun i => sol.factorOk i = true) 2569 2623 :=
  ((Range.of_test factors_2569).append
    (Range.of_test factors_2599)).append
    ((Range.of_test factors_2618).append
    ((Range.of_test factors_2621).append
    (Range.of_test factors_2622)))

end QED.FourLoop.LoopB.NumB.System
