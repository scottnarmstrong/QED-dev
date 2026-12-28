/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the triangular factors, for the numbers 2941 to 2958
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem factors_2941 : testFrom (sol.factorOk) 2941 6 = true := by
  decide +kernel

theorem factors_2947 : testFrom (sol.factorOk) 2947 12 = true := by
  decide +kernel

theorem factors24 : Range (fun i => sol.factorOk i = true) 2941 2959 :=
  (Range.of_test factors_2941).append
    (Range.of_test factors_2947)

end QED.FourLoop.LoopC.NumC.Solution
