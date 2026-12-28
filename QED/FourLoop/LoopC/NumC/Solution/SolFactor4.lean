/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 1564 to 1879
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_1564 : testFrom (sol.factorOk) 1564 64 = true := by
  decide +kernel

theorem factors_1628 : testFrom (sol.factorOk) 1628 64 = true := by
  decide +kernel

theorem factors_1692 : testFrom (sol.factorOk) 1692 64 = true := by
  decide +kernel

theorem factors_1756 : testFrom (sol.factorOk) 1756 64 = true := by
  decide +kernel

theorem factors_1820 : testFrom (sol.factorOk) 1820 60 = true := by
  decide +kernel

theorem factors4 : Range (fun i => sol.factorOk i = true) 1564 1880 :=
  ((Range.of_test factors_1564).append
    (Range.of_test factors_1628)).append
    ((Range.of_test factors_1692).append
    ((Range.of_test factors_1756).append
    (Range.of_test factors_1820)))

end QED.FourLoop.LoopC.NumC.Solution
