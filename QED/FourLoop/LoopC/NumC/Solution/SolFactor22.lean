/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 2905 to 2939
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_2905 : testFrom (sol.factorOk) 2905 1 = true := by
  decide +kernel

theorem factors_2906 : testFrom (sol.factorOk) 2906 21 = true := by
  decide +kernel

theorem factors_2927 : testFrom (sol.factorOk) 2927 13 = true := by
  decide +kernel

theorem factors22 : Range (fun i => sol.factorOk i = true) 2905 2940 :=
  (Range.of_test factors_2905).append
    ((Range.of_test factors_2906).append
    (Range.of_test factors_2927))

end QED.FourLoop.LoopC.NumC.Solution
