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
# The test of the rows, for the numbers 32 to 63
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem lines_32 : testFrom (sol.lineOk rowTab (renum K solPerm)) 32 32 = true := by
  decide +kernel

theorem lines1 : Range (fun i => sol.lineOk rowTab (renum K solPerm) i = true) 32 64 :=
  Range.of_test lines_32

end QED.FourLoop.LoopC.NumC.Solution
