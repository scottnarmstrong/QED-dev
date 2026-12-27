/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOneD.Num.Panel2Data
public import QED.Quadrature.ResidualFast

/-!
# The system in `y`: the tests on `[1/8, 1/4]`

The finite tests of the residual, of the coefficients of the system and of the growth constant.
The numbers are written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.FourLoop.QuenchedLoop.Num.Panel2

/-- The unit of the residual test. -/
def scale : ℕ := 2 ^ 400

theorem side_test : (Nat.ble 1 64 && Nat.ble 1 1000 &&
    Nat.ble 1 0x28adc2fb2000000000000000000000000000000000000000 &&
    Nat.ble 1 4 &&
    Nat.ble 1 0x100000000000000000 &&
    Nat.ble 1 scale && decide ((0 : ℤ) < 1) &&
    Nat.beq sol.length wt.length && noInh eqs) = true := by decide +kernel

theorem residual_test : rows 138 365 515 0 125 den sol sol eqs = true := by decide +kernel

theorem match_fast : matchFast 138 0x100000000000000000
    12 4 64 251 (2 ^ 48)
    den eqs (systemDen ++ List.replicate 0 0) systemNum = true := by decide +kernel

theorem match_test : matchAll 138 0x100000000000000000
    (8 + 1 * (4 : ℕ)) (1 * (4 : ℕ)) 64
    den eqs (systemDen ++ List.replicate 0 0) systemNum = true :=
  matchFast_sound (by norm_num) (by norm_num) match_fast

theorem quick_test : quickRate 261 250 8 1 64
    0x28adc2fb2000000000000000000000000000000000000000
    35347 1000 wt (systemDen ++ List.replicate 0 0) systemNum 4 = true := by decide +kernel

theorem rate_test : rateAll 8 1 64
    0x28adc2fb2000000000000000000000000000000000000000
    35347 1000 wt (systemDen ++ List.replicate 0 0) systemNum 4 = true :=
  rateAll_of_quick quick_test

theorem size_test : errAll (125 * (0x100000000000000000 * scale))
    (1302486351267793 *
      (2 ^ 360 * ((1 : ℤ).toNat * 4 *
      0x28adc2fb2000000000000000000000000000000000000000)))
    eqs wt = true := by decide +kernel

end QED.FourLoop.QuenchedLoop.Num.Panel2

end
