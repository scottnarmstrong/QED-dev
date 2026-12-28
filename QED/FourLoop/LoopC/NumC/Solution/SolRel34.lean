/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 1875 to 1911
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_1875 : testFrom (sol.relOk) 1875 4 = true := by
  decide +kernel

theorem relations_1879 : testFrom (sol.relOk) 1879 9 = true := by
  decide +kernel

theorem relations_1888 : testFrom (sol.relOk) 1888 18 = true := by
  decide +kernel

theorem relations_1906 : testFrom (sol.relOk) 1906 6 = true := by
  decide +kernel

theorem relations34 : Range (fun i => sol.relOk i = true) 1875 1912 :=
  ((Range.of_test relations_1875).append
    (Range.of_test relations_1879)).append
    ((Range.of_test relations_1888).append
    (Range.of_test relations_1906))

end QED.FourLoop.LoopC.NumC.Solution
