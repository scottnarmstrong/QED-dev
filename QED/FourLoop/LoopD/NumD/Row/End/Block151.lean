/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Row.End.Data

/-!
# The test of the block 151
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Row.End

open QED.FourLoop.Passage QED.FourLoop.Passage.Packed

theorem block151 : blockCode data 30 1307 mult 299 187 6 1 x151 1348 6 y151 = true := by
  decide +kernel

end QED.FourLoop.LoopD.NumD.Row.End
