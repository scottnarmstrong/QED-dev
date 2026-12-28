/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolData
public import QED.FourLoop.LoopC.NumC.Solution.SolTab
public import QED.FourLoop.LoopC.NumC.Solution.SolList

/-!
# The test of the rows, for the numbers 192 to 222
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem lines_192 : testFrom (sol.lineOk rowTab (renum K solPerm)) 192 31 = true := by
  decide +kernel

theorem lines6 : Range (fun i => sol.lineOk rowTab (renum K solPerm) i = true) 192 223 :=
  Range.of_test lines_192

end QED.FourLoop.LoopC.NumC.Solution
