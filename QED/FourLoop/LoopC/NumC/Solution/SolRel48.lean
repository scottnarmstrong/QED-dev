/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 2381 to 2453
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_2381 : testFrom (sol.relOk) 2381 14 = true := by
  decide +kernel

theorem relations_2395 : testFrom (sol.relOk) 2395 21 = true := by
  decide +kernel

theorem relations_2416 : testFrom (sol.relOk) 2416 30 = true := by
  decide +kernel

theorem relations_2446 : testFrom (sol.relOk) 2446 8 = true := by
  decide +kernel

theorem relations48 : Range (fun i => sol.relOk i = true) 2381 2454 :=
  ((Range.of_test relations_2381).append
    (Range.of_test relations_2395)).append
    ((Range.of_test relations_2416).append
    (Range.of_test relations_2446))

end QED.FourLoop.LoopC.NumC.Solution
