/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Row.End.Data

/-!
# The test of the block 1
-/

@[expose] public section

namespace QED.FourLoop.LoopC.NumC.Row.End

open QED.FourLoop.Passage QED.FourLoop.Passage.Packed

theorem block1 : blockCode data 26 416 mult 210 107 103 1 x1 435 8 y1 = true := by
  decide +kernel

end QED.FourLoop.LoopC.NumC.Row.End
