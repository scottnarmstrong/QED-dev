/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOneD.Num.Panel3Data
public import QED.Quadrature.ResidualFast

/-!
# The system in `y`: the tests on `[1/4, 1/2]`

The finite tests of the residual, of the coefficients of the system and of the growth constant.
The numbers are written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.FourLoop.QuenchedLoop.Num.Panel3

/-- The unit of the residual test. -/
def scale : ℕ := 2 ^ 400

theorem side_test : (Nat.ble 1 32 && Nat.ble 1 1000 &&
    Nat.ble 1 0x6831e84785554000000000000000000000000000 &&
    Nat.ble 1 4 &&
    Nat.ble 1 0x100000000000000000 &&
    Nat.ble 1 scale && decide ((0 : ℤ) < 1) &&
    Nat.beq sol.length wt.length && noInh eqs) = true := by decide +kernel

theorem residual_test : rows 105 365 483 0 181 den sol sol eqs = true := by decide +kernel

theorem match_fast : matchFast 105 0x100000000000000000
    12 4 32 227 (2 ^ 48)
    den eqs (systemDen ++ List.replicate 0 0) systemNum = true := by decide +kernel

theorem match_test : matchAll 105 0x100000000000000000
    (8 + 1 * (4 : ℕ)) (1 * (4 : ℕ)) 32
    den eqs (systemDen ++ List.replicate 0 0) systemNum = true :=
  matchFast_sound (by norm_num) (by norm_num) match_fast

theorem quick_test : quickRate 232 221 8 1 32
    0x6831e84785554000000000000000000000000000
    23071 1000 wt (systemDen ++ List.replicate 0 0) systemNum 4 = true := by decide +kernel

theorem rate_test : rateAll 8 1 32
    0x6831e84785554000000000000000000000000000
    23071 1000 wt (systemDen ++ List.replicate 0 0) systemNum 4 = true :=
  rateAll_of_quick quick_test

theorem size_test : errAll (181 * (0x100000000000000000 * scale))
    (332024635771537 *
      (2 ^ 360 * ((1 : ℤ).toNat * 4 *
      0x6831e84785554000000000000000000000000000)))
    eqs wt = true := by decide +kernel

end QED.FourLoop.QuenchedLoop.Num.Panel3

end
