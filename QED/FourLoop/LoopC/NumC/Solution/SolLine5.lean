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
# The test of the rows, for the numbers 160 to 191
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

theorem lines_160 : testFrom (sol.lineOk rowTab (renum K solPerm)) 160 32 = true := by
  decide +kernel

theorem lines5 : Range (fun i => sol.lineOk rowTab (renum K solPerm) i = true) 160 192 :=
  Range.of_test lines_160

end QED.FourLoop.LoopC.NumC.Solution
