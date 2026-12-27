/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.Point13Data
public import QED.FourLoop.SetThree.Num.Disc.Errors
public import QED.FourLoop.SetThree.Num.Disc.D31.Data
public import QED.FourLoop.SetThree.Num.Disc.D31.Path

/-!
# The tests of the conditions at `T = 13 / 8`
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem end13_len : allN 26 (fun c => Nat.beq (disc31.getD c .zero).sol.length 50) = true := by
  decide +kernel

theorem end13_vals : allN 26 (fun c => valTest (-1) (disc31.getD c .zero).sol
    (end13.v.getD c [])) = true := by decide +kernel

/-- **The values at `T = 13 / 8`.** -/
theorem end13_passed : end13.Passed 50 base31.wt disc31 (-1) errDown13 where
  len c hc := allN_get end13_len c hc
  vals c hc := allN_get end13_vals c hc
  size := by decide +kernel

theorem row1a_test : row1a.test end13 50 26 base31.wt errDown13 = true := by decide +kernel

theorem row1b_test : row1b.test end13 50 26 base31.wt errDown13 = true := by decide +kernel

end QED.FourLoop.SetThree.Num.Final
