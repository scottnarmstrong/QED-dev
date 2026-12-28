/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 2670 to 2714
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_2670 : testFrom (sol.factorOk) 2670 12 = true := by
  decide +kernel

theorem factors_2682 : testFrom (sol.factorOk) 2682 20 = true := by
  decide +kernel

theorem factors_2702 : testFrom (sol.factorOk) 2702 9 = true := by
  decide +kernel

theorem factors_2711 : testFrom (sol.factorOk) 2711 4 = true := by
  decide +kernel

theorem factors15 : Range (fun i => sol.factorOk i = true) 2670 2715 :=
  ((Range.of_test factors_2670).append
    (Range.of_test factors_2682)).append
    ((Range.of_test factors_2702).append
    (Range.of_test factors_2711))

end QED.FourLoop.LoopC.NumC.Solution
