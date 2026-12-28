/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData

/-!
# The test of the relations, for the numbers 1842 to 1868
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem relations_1842 : testFrom (sol.relOk) 1842 10 = true := by
  decide +kernel

theorem relations_1852 : testFrom (sol.relOk) 1852 15 = true := by
  decide +kernel

theorem relations_1867 : testFrom (sol.relOk) 1867 2 = true := by
  decide +kernel

theorem relations32 : Range (fun i => sol.relOk i = true) 1842 1869 :=
  (Range.of_test relations_1842).append
    ((Range.of_test relations_1852).append
    (Range.of_test relations_1867))

end QED.FourLoop.LoopB.NumB.System
