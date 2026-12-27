/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.Point38Data
public import QED.FourLoop.SetThree.Num.Disc.Errors
public import QED.FourLoop.SetThree.Num.Disc.D1.Data
public import QED.FourLoop.SetThree.Num.Disc.D1.Path

/-!
# The tests of the conditions at `T = 3 / 8`
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem end38_len : allN 26 (fun c => Nat.beq (disc1.getD c .zero).sol.length 50) = true := by
  decide +kernel

theorem end38_vals : allN 26 (fun c => valTest (-1) (disc1.getD c .zero).sol
    (end38.v.getD c [])) = true := by decide +kernel

/-- **The values at `T = 3 / 8`.** -/
theorem end38_passed : end38.Passed 50 base1.wt disc1 (-1) errDown where
  len c hc := allN_get end38_len c hc
  vals c hc := allN_get end38_vals c hc
  size := by decide +kernel

theorem rowZero0_0_test : rowZero0_0.test end38 50 26 base1.wt errDown = true := by decide +kernel

theorem rowZero1_0_test : rowZero1_0.test end38 50 26 base1.wt errDown = true := by decide +kernel

theorem rowZero1_1_test : rowZero1_1.test end38 50 26 base1.wt errDown = true := by decide +kernel

theorem rowZero2_0_test : rowZero2_0.test end38 50 26 base1.wt errDown = true := by decide +kernel

theorem rowZero2_1_test : rowZero2_1.test end38 50 26 base1.wt errDown = true := by decide +kernel

theorem rowZero2_2_test : rowZero2_2.test end38 50 26 base1.wt errDown = true := by decide +kernel

end QED.FourLoop.SetThree.Num.Final
