/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 231 to 326
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_231 : testFrom (sol.relOk) 231 32 = true := by
  decide +kernel

theorem relations_263 : testFrom (sol.relOk) 263 32 = true := by
  decide +kernel

theorem relations_295 : testFrom (sol.relOk) 295 32 = true := by
  decide +kernel

theorem relations2 : Range (fun i => sol.relOk i = true) 231 327 :=
  (Range.of_test relations_231).append
    ((Range.of_test relations_263).append
    (Range.of_test relations_295))

end QED.FourLoop.LoopC.NumC.Solution
