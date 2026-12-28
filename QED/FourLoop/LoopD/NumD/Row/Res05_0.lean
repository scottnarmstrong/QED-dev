/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Row.Matrix
public import QED.FourLoop.Passage.RowTableTag
public import QED.FourLoop.LoopD.NumD.Row.Leg05_0

/-!
# The test of a block of the leg 5
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

theorem res5_0_tag :
    withColsT 1 cs (fun S => b5_0.farCheckT 2 N [] S 222953472 51651889717818) = true := by
  decide +kernel

theorem res5_0 :
    withCols 1 cs (fun S => b5_0.farCheck 2 N [] S 222953472 51651889717818) = true :=
  farCheck_of_tag (B := b5_0) (A := 2) (N := N) (os := []) (cs := cs)
    (m₁ := 222953472) (m₂ := 51651889717818)
    res5_0_tag

end

end QED.FourLoop.LoopD.NumD.Row
