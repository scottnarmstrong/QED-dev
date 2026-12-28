/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowTableTag
public import QED.FourLoop.LoopB.NumB.Row.Matrix
public import QED.FourLoop.LoopB.NumB.Row.Leg00

/-!
# The test of a block of the leg 0
-/

@[expose] public section

namespace QED.FourLoop.LoopB.NumB.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

theorem res0_0_tag : withColsT 1 cs (fun S => b0_0.finCheckT N [] S 512 73768) = true := by
  decide +kernel

theorem res0_0 : withCols 1 cs (fun S => b0_0.finCheck N [] S 512 73768) = true :=
  finCheck_of_tag (B := b0_0) (cs := cs) (N := N) (os := []) (m₁ := 512) (m₂ := 73768) res0_0_tag

end

end QED.FourLoop.LoopB.NumB.Row
