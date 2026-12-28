/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 2864 to 2904
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_2864 : testFrom (sol.factorOk) 2864 21 = true := by
  decide +kernel

theorem factors_2885 : testFrom (sol.factorOk) 2885 1 = true := by
  decide +kernel

theorem factors_2886 : testFrom (sol.factorOk) 2886 1 = true := by
  decide +kernel

theorem factors_2887 : testFrom (sol.factorOk) 2887 18 = true := by
  decide +kernel

theorem factors21 : Range (fun i => sol.factorOk i = true) 2864 2905 :=
  ((Range.of_test factors_2864).append
    (Range.of_test factors_2885)).append
    ((Range.of_test factors_2886).append
    (Range.of_test factors_2887))

end QED.FourLoop.LoopC.NumC.Solution
