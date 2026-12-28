/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 1805 to 1833
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_1805 : testFrom (sol.relOk) 1805 1 = true := by
  decide +kernel

theorem relations_1806 : testFrom (sol.relOk) 1806 15 = true := by
  decide +kernel

theorem relations_1821 : testFrom (sol.relOk) 1821 6 = true := by
  decide +kernel

theorem relations_1827 : testFrom (sol.relOk) 1827 7 = true := by
  decide +kernel

theorem relations29 : Range (fun i => sol.relOk i = true) 1805 1834 :=
  ((Range.of_test relations_1805).append
    (Range.of_test relations_1806)).append
    ((Range.of_test relations_1821).append
    (Range.of_test relations_1827))

end QED.FourLoop.LoopB.NumB.System
