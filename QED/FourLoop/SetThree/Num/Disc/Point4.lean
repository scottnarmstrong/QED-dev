/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.Point4Data
public import QED.FourLoop.SetThree.Num.Disc.Errors
public import QED.FourLoop.SetThree.Num.Disc.D4.Data
public import QED.FourLoop.SetThree.Num.Disc.D4.Path

/-!
# The tests of the conditions at `T = 23 / 4`
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem end4_len : allN 26 (fun c => Nat.beq (disc4.getD c .zero).sol.length 51) = true := by
  decide +kernel

theorem end4_vals : allN 26 (fun c => valTest (1) (disc4.getD c .zero).sol
    (end4.v.getD c [])) = true := by decide +kernel

/-- **The values at `T = 23 / 4`.** -/
theorem end4_passed : end4.Passed 51 base4.wt disc4 (1) errUp4 where
  len c hc := allN_get end4_len c hc
  vals c hc := allN_get end4_vals c hc
  size := by decide +kernel

theorem row1_test : row1.test end4 51 26 base4.wt errUp4 = true := by decide +kernel

theorem row3_test : row3.test end4 51 26 base4.wt errUp4 = true := by decide +kernel

theorem row6_test : row6.test end4 51 26 base4.wt errUp4 = true := by decide +kernel

theorem rowFar_test : rowFar.test end4 51 26 base4.wt errUp4 = true := by decide +kernel

end QED.FourLoop.SetThree.Num.Final
