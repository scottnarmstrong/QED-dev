/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.SolData
public import QED.FourLoop.LoopB.NumB.System.SolTab
public import QED.FourLoop.LoopB.NumB.System.Ready

/-!
# The test of the rows, for the numbers 128 to 154
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

theorem lines_128 : testFrom (sol.lineOk rowTab (renum K solPerm)) 128 27 = true := by
  decide +kernel

theorem lines4 : Range (fun i => sol.lineOk rowTab (renum K solPerm) i = true) 128 155 :=
  Range.of_test lines_128

end QED.FourLoop.LoopB.NumB.System
