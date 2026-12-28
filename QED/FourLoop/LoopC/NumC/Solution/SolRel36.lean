/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData

/-!
# The test of the relations, for the numbers 1913 to 1969
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem relations_1913 : testFrom (sol.relOk) 1913 10 = true := by
  decide +kernel

theorem relations_1923 : testFrom (sol.relOk) 1923 1 = true := by
  decide +kernel

theorem relations_1924 : testFrom (sol.relOk) 1924 32 = true := by
  decide +kernel

theorem relations_1956 : testFrom (sol.relOk) 1956 10 = true := by
  decide +kernel

theorem relations_1966 : testFrom (sol.relOk) 1966 4 = true := by
  decide +kernel

theorem relations36 : Range (fun i => sol.relOk i = true) 1913 1970 :=
  ((Range.of_test relations_1913).append
    (Range.of_test relations_1923)).append
    ((Range.of_test relations_1924).append
    ((Range.of_test relations_1956).append
    (Range.of_test relations_1966)))

end QED.FourLoop.LoopC.NumC.Solution
