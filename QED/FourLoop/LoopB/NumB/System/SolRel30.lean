/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 1834 to 1840
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_1834 : testFrom (sol.relOk) 1834 4 = true := by
  decide +kernel

theorem relations_1838 : testFrom (sol.relOk) 1838 1 = true := by
  decide +kernel

theorem relations_1839 : testFrom (sol.relOk) 1839 2 = true := by
  decide +kernel

theorem relations30 : Range (fun i => sol.relOk i = true) 1834 1841 :=
  (Range.of_test relations_1834).append
    ((Range.of_test relations_1838).append
    (Range.of_test relations_1839))

end QED.FourLoop.LoopB.NumB.System
