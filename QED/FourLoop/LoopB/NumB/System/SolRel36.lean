/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 1919 to 1981
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_1919 : testFrom (sol.relOk) 1919 32 = true := by
  decide +kernel

theorem relations_1951 : testFrom (sol.relOk) 1951 7 = true := by
  decide +kernel

theorem relations_1958 : testFrom (sol.relOk) 1958 11 = true := by
  decide +kernel

theorem relations_1969 : testFrom (sol.relOk) 1969 11 = true := by
  decide +kernel

theorem relations_1980 : testFrom (sol.relOk) 1980 2 = true := by
  decide +kernel

theorem relations36 : Range (fun i => sol.relOk i = true) 1919 1982 :=
  ((Range.of_test relations_1919).append
    (Range.of_test relations_1951)).append
    ((Range.of_test relations_1958).append
    ((Range.of_test relations_1969).append
    (Range.of_test relations_1980)))

end QED.FourLoop.LoopB.NumB.System
