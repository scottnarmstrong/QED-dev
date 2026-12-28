/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 1880 to 2000
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_1880 : testFrom (sol.factorOk) 1880 32 = true := by
  decide +kernel

theorem factors_1912 : testFrom (sol.factorOk) 1912 11 = true := by
  decide +kernel

theorem factors_1923 : testFrom (sol.factorOk) 1923 43 = true := by
  decide +kernel

theorem factors_1966 : testFrom (sol.factorOk) 1966 35 = true := by
  decide +kernel

theorem factors5 : Range (fun i => sol.factorOk i = true) 1880 2001 :=
  ((Range.of_test factors_1880).append
    (Range.of_test factors_1912)).append
    ((Range.of_test factors_1923).append
    (Range.of_test factors_1966))

end QED.FourLoop.LoopC.NumC.Solution
