/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.NumA.Row.Matrix
public import QED.FourLoop.LoopA.NumA.Row.Leg00
public import QED.FourLoop.LoopA.NumA.Row.EndZero

/-!
# The end of the row at `0`: the tests
-/

@[expose] public section

namespace QED.FourLoop.LoopA.NumA.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

theorem zero_test0 :
    (b0_0.finEnd zeroEnd0.den zeroEnd0.w zeroEnd0.coef).test
      (fun l => cvFin 0 1 1 l 7) zeroRows zeroSize zeroRowSize N 0 0 (1 ^ 7) = true := by
  decide +kernel

theorem zero_test1 :
    (b0_1.finEnd zeroEnd1.den zeroEnd1.w zeroEnd1.coef).test
      (fun l => cvFin 0 1 1 l 7) zeroRows zeroSize zeroRowSize N 0 0 (1 ^ 7) = true := by
  decide +kernel

theorem zero_first0 : withCols 1 cs (fun S => b0_0.finFirst S 2550
    ((b0_0.finEnd zeroEnd0.den zeroEnd0.w zeroEnd0.coef).tgt
      (fun l => cvFin 0 1 1 l 7) zeroRows zeroSize (0 + 0) (1 ^ 7))) = true := by
  decide +kernel

theorem zero_first1 : withCols 1 cs (fun S => b0_1.finFirst S 2550
    ((b0_1.finEnd zeroEnd1.den zeroEnd1.w zeroEnd1.coef).tgt
      (fun l => cvFin 0 1 1 l 7) zeroRows zeroSize (0 + 0) (1 ^ 7))) = true := by
  decide +kernel

end

end QED.FourLoop.LoopA.NumA.Row
