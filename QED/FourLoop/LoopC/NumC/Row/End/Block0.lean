/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Row.End.Data

/-!
# The test of the block 0
-/

@[expose] public section

namespace QED.FourLoop.LoopC.NumC.Row.End

open QED.FourLoop.Passage QED.FourLoop.Passage.Packed

theorem block0 : blockCode data 26 416 mult 210 0 107 1 x0 435 8 y0 = true := by
  decide +kernel

end QED.FourLoop.LoopC.NumC.Row.End
