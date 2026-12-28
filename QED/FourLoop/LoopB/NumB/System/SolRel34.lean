/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 1870 to 1917
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_1870 : testFrom (sol.relOk) 1870 24 = true := by
  decide +kernel

theorem relations_1894 : testFrom (sol.relOk) 1894 13 = true := by
  decide +kernel

theorem relations_1907 : testFrom (sol.relOk) 1907 10 = true := by
  decide +kernel

theorem relations_1917 : testFrom (sol.relOk) 1917 1 = true := by
  decide +kernel

theorem relations34 : Range (fun i => sol.relOk i = true) 1870 1918 :=
  ((Range.of_test relations_1870).append
    (Range.of_test relations_1894)).append
    ((Range.of_test relations_1907).append
    (Range.of_test relations_1917))

end QED.FourLoop.LoopB.NumB.System
