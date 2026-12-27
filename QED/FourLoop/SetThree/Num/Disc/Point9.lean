/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.Point9Data
public import QED.FourLoop.SetThree.Num.Disc.Errors
public import QED.FourLoop.SetThree.Num.Disc.D59.Data
public import QED.FourLoop.SetThree.Num.Disc.D59.Path

/-!
# The tests of the conditions at `T = 9`
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem end9_len : allN 26 (fun c => Nat.beq (disc59.getD c .zero).sol.length 51) = true := by
  decide +kernel

theorem end9_vals : allN 26 (fun c => valTest (1) (disc59.getD c .zero).sol
    (end9.v.getD c [])) = true := by decide +kernel

/-- **The values at `T = 9`.** -/
theorem end9_passed : end9.Passed 51 base59.wt disc59 (1) errUp9 where
  len c hc := allN_get end9_len c hc
  vals c hc := allN_get end9_vals c hc
  size := by decide +kernel

theorem row16_test : row16.test end9 51 26 base59.wt errUp9 = true := by decide +kernel

end QED.FourLoop.SetThree.Num.Final
