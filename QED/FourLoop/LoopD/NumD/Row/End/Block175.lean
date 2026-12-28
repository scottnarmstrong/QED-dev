/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Row.End.Data

/-!
# The test of the block 175
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Row.End

open QED.FourLoop.Passage QED.FourLoop.Passage.Packed

theorem block175 : blockCode data 30 1307 mult 299 261 2 1 x175 1348 6 y175 = true := by
  decide +kernel

end QED.FourLoop.LoopD.NumD.Row.End
