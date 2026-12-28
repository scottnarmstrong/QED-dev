/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 1195 to 1309
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_1195 : testFrom (sol.factorOk) 1195 64 = true := by
  decide +kernel

theorem factors_1259 : testFrom (sol.factorOk) 1259 25 = true := by
  decide +kernel

theorem factors_1284 : testFrom (sol.factorOk) 1284 21 = true := by
  decide +kernel

theorem factors_1305 : testFrom (sol.factorOk) 1305 4 = true := by
  decide +kernel

theorem factors_1309 : testFrom (sol.factorOk) 1309 1 = true := by
  decide +kernel

theorem factors2 : Range (fun i => sol.factorOk i = true) 1195 1310 :=
  ((Range.of_test factors_1195).append
    (Range.of_test factors_1259)).append
    ((Range.of_test factors_1284).append
    ((Range.of_test factors_1305).append
    (Range.of_test factors_1309)))

end QED.FourLoop.LoopC.NumC.Solution
