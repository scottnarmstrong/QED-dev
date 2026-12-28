/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowTableTag
public import QED.FourLoop.LoopD.NumD.Row.Matrix
public import QED.FourLoop.LoopD.NumD.Row.Leg04_0

/-!
# The test of a block of the leg 4
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

theorem res4_0_tag :
    withColsT 1 cs (fun S => b4_0.finCheckT N [] S 222953472 51651889717818) = true := by
  decide +kernel

theorem res4_0 : withCols 1 cs (fun S => b4_0.finCheck N [] S 222953472 51651889717818) = true :=
  finCheck_of_tag (B := b4_0) (cs := cs) (N := N) (os := []) (m₁ := 222953472)
    (m₂ := 51651889717818) res4_0_tag

end

end QED.FourLoop.LoopD.NumD.Row
