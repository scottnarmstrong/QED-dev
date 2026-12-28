/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.NumA.Row.Matrix
public import QED.FourLoop.LoopA.NumA.Row.Leg09
public import QED.FourLoop.LoopA.NumA.Row.EndInf

/-!
# The end of the row at infinity: the tests
-/

@[expose] public section

namespace QED.FourLoop.LoopA.NumA.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

theorem inf_test0 :
    (b9_0.farEnd infEnd0.den infEnd0.w infEnd0.coef).test
      (fun l => cvFar 1 32 l 27) infRows infSize infRowSize N 0 27 (1 ^ 27) = true := by
  decide +kernel

theorem inf_first0 : withCols 1 cs (fun S => b9_0.farFirst S 2550
    ((b9_0.farEnd infEnd0.den infEnd0.w infEnd0.coef).tgt
      (fun l => cvFar 1 32 l 27) infRows infSize (0 + 27) (1 ^ 27))) = true := by
  decide +kernel

end

end QED.FourLoop.LoopA.NumA.Row
