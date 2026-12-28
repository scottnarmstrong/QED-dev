/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Row.Sing02.Data

/-!
# The test of the block 7
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Row.Sing02

open QED.FourLoop.Passage QED.FourLoop.Passage.Packed

theorem block7 : blockCode data 9 2 mult 299 70 21 1 x7 348 7 y7 = true := by
  decide +kernel

end QED.FourLoop.LoopD.NumD.Row.Sing02
