/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegLowTag
public import QED.FourLoop.Passage.RowStored
public import QED.FourLoop.LoopC.NumC.Row.Matrix
public import QED.FourLoop.LoopC.NumC.Row.Leg05
public import QED.FourLoop.LoopC.NumC.Row.Decay

/-!
# The first coefficients of a block of the last leg
-/

@[expose] public section

namespace QED.FourLoop.LoopC.NumC.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

theorem start0_tag : withColsT 1 cs (fun S =>
    Block.startTestT b5_0 S 256 (Stored.decOf decay) 0 3 first0) = true := by
  decide +kernel

theorem start0 : withCols 1 cs (fun S =>
    Block.startTest b5_0 S 256 (Stored.decOf decay) 0 3 first0) = true :=
  startTest_of_tag (B := b5_0) (cs := cs) (m₁ := 256) (dec := Stored.decOf decay) (j₀ := 0)
    (m := 3) (v := first0) start0_tag

end

end QED.FourLoop.LoopC.NumC.Row
