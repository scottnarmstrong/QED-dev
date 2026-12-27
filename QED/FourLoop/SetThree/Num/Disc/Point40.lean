/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.Point40Data
public import QED.FourLoop.SetThree.Num.Disc.Errors
public import QED.FourLoop.SetThree.Num.Disc.D63.Data
public import QED.FourLoop.SetThree.Num.Disc.D63.Path

/-!
# The tests of the conditions at `T = 40`
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem end40_len : allN 26 (fun c => Nat.beq (disc63.getD c .zero).sol.length 51) = true := by
  decide +kernel

theorem end40_vals : allN 26 (fun c => valTest (1) (disc63.getD c .zero).sol
    (end40.v.getD c [])) = true := by decide +kernel

/-- **The values at `T = 40`.** -/
theorem end40_passed : end40.Passed 51 base63.wt disc63 (1) errUp where
  len c hc := allN_get end40_len c hc
  vals c hc := allN_get end40_vals c hc
  size := by decide +kernel

theorem rowInf0_0_test : rowInf0_0.test end40 51 26 base63.wt errUp = true := by decide +kernel

theorem rowInf1_0_test : rowInf1_0.test end40 51 26 base63.wt errUp = true := by decide +kernel

theorem rowInf1_1_test : rowInf1_1.test end40 51 26 base63.wt errUp = true := by decide +kernel

theorem rowInf1_2_test : rowInf1_2.test end40 51 26 base63.wt errUp = true := by decide +kernel

theorem rowInf2_0_test : rowInf2_0.test end40 51 26 base63.wt errUp = true := by decide +kernel

theorem rowInf2_1_test : rowInf2_1.test end40 51 26 base63.wt errUp = true := by decide +kernel

theorem rowInf2_2_test : rowInf2_2.test end40 51 26 base63.wt errUp = true := by decide +kernel

theorem rowInf2_3_test : rowInf2_3.test end40 51 26 base63.wt errUp = true := by decide +kernel

theorem rowInf2_4_test : rowInf2_4.test end40 51 26 base63.wt errUp = true := by decide +kernel

theorem rowInf3_1_test : rowInf3_1.test end40 51 26 base63.wt errUp = true := by decide +kernel

theorem rowInf3_2_test : rowInf3_2.test end40 51 26 base63.wt errUp = true := by decide +kernel

theorem rowInf3_3_test : rowInf3_3.test end40 51 26 base63.wt errUp = true := by decide +kernel

theorem rowInf3_4_test : rowInf3_4.test end40 51 26 base63.wt errUp = true := by decide +kernel

theorem rowInf3_5_test : rowInf3_5.test end40 51 26 base63.wt errUp = true := by decide +kernel

theorem rowLast_test : rowLast.test end40 51 26 base63.wt errUp = true := by decide +kernel

end QED.FourLoop.SetThree.Num.Final
