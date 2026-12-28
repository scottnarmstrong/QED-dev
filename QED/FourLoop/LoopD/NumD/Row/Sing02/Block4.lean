/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Row.Sing02.Data

/-!
# The test of the block 4
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Row.Sing02

open QED.FourLoop.Passage QED.FourLoop.Passage.Packed

theorem block4 : blockCode data 9 2 mult 299 33 11 1 x4 348 7 y4 = true := by
  decide +kernel

end QED.FourLoop.LoopD.NumD.Row.Sing02
