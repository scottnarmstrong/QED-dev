/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegKnownTag
public import QED.FourLoop.LoopD.NumD.Row.Matrix
public import QED.FourLoop.LoopD.NumD.Row.Leg05
public import QED.FourLoop.LoopD.NumD.Row.Decay
public import QED.FourLoop.LoopD.NumD.Row.Label1
public import QED.FourLoop.LoopD.NumD.Row.Label0

/-!
# The first coefficients of a block of the last leg
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

theorem start1_tag : withColsT 1 cs (fun S =>
    Block.knownTestT b5_1 lab1 N S 222953472 51651889717818 (Stored.decOf decay) 0 1 first1
      known vs1 labels) = true := by
  decide +kernel

theorem start1 : withCols 1 cs (fun S =>
    Block.knownTest b5_1 lab1 N S 222953472 51651889717818 (Stored.decOf decay) 0 1 first1
      known vs1 labels) = true :=
  knownTest_of_tag (B := b5_1) (F := lab1) (N := N) (cs := cs) (m₁ := 222953472)
    (m₂ := 51651889717818) (dec := Stored.decOf decay) (j₀ := 0) (m := 1) (v := first1)
    (ks := known) (vs := vs1) (ls := labels) start1_tag

end

end QED.FourLoop.LoopD.NumD.Row
