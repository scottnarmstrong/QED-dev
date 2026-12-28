/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 608 to 621
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_608 : testFrom (sol.relOk) 608 1 = true := by
  decide +kernel

theorem relations_609 : testFrom (sol.relOk) 609 12 = true := by
  decide +kernel

theorem relations_621 : testFrom (sol.relOk) 621 1 = true := by
  decide +kernel

theorem relations5 : Range (fun i => sol.relOk i = true) 608 622 :=
  (Range.of_test relations_608).append
    ((Range.of_test relations_609).append
    (Range.of_test relations_621))

end QED.FourLoop.LoopB.NumB.System
