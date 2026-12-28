/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 2866 to 2904
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_2866 : testFrom (sol.relOk) 2866 9 = true := by
  decide +kernel

theorem relations_2875 : testFrom (sol.relOk) 2875 11 = true := by
  decide +kernel

theorem relations_2886 : testFrom (sol.relOk) 2886 3 = true := by
  decide +kernel

theorem relations_2889 : testFrom (sol.relOk) 2889 16 = true := by
  decide +kernel

theorem relations61 : Range (fun i => sol.relOk i = true) 2866 2905 :=
  ((Range.of_test relations_2866).append
    (Range.of_test relations_2875)).append
    ((Range.of_test relations_2886).append
    (Range.of_test relations_2889))

end QED.FourLoop.LoopC.NumC.Solution
