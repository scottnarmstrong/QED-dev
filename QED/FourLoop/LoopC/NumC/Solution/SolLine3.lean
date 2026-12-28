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
# The test of the rows, for the numbers 96 to 127
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem lines_96 : testFrom (sol.lineOk rowTab (renum K solPerm)) 96 32 = true := by
  decide +kernel

theorem lines3 : Range (fun i => sol.lineOk rowTab (renum K solPerm) i = true) 96 128 :=
  Range.of_test lines_96

end QED.FourLoop.LoopC.NumC.Solution
