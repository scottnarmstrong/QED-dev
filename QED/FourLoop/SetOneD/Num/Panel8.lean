/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOneD.Num.Panel8Data
public import QED.Quadrature.ResidualFast

/-!
# The system in `y`: the tests on `[31/32, 63/64]`

The finite tests of the residual, of the coefficients of the system and of the growth constant.
The numbers are written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.FourLoop.QuenchedLoop.Num.Panel8

/-- The unit of the residual test. -/
def scale : ℕ := 2 ^ 400

theorem side_test : (Nat.ble 1 512 && Nat.ble 1 1000 &&
    Nat.ble 1 0xabf664e639fef10cbb5c000000000000000000000000000000000000000000000000 &&
    Nat.ble 1 4 &&
    Nat.ble 1 0x100000000000000000 &&
    Nat.ble 1 scale && decide ((0 : ℤ) < 1) &&
    Nat.beq sol.length wt.length && noInh eqs) = true := by decide +kernel

theorem residual_test : rows 217 365 595 0 249 den sol sol eqs = true := by decide +kernel

theorem match_fast : matchFast 217 0x100000000000000000
    500 4 512 367 (2 ^ 48)
    den eqs (systemDen ++ List.replicate 0 0) systemNum = true := by decide +kernel

theorem match_test : matchAll 217 0x100000000000000000
    (496 + 1 * (4 : ℕ)) (1 * (4 : ℕ)) 512
    den eqs (systemDen ++ List.replicate 0 0) systemNum = true :=
  matchFast_sound (by norm_num) (by norm_num) match_fast

theorem quick_test : quickRate 363 352 496 1 512
    0xabf664e639fef10cbb5c000000000000000000000000000000000000000000000000
    276521 1000 wt (systemDen ++ List.replicate 0 0) systemNum 4 = true := by decide +kernel

theorem rate_test : rateAll 496 1 512
    0xabf664e639fef10cbb5c000000000000000000000000000000000000000000000000
    276521 1000 wt (systemDen ++ List.replicate 0 0) systemNum 4 = true :=
  rateAll_of_quick quick_test

theorem size_test : errAll (249 * (0x100000000000000000 * scale))
    (7626191896665 *
      (2 ^ 360 * ((1 : ℤ).toNat * 4 *
      0xabf664e639fef10cbb5c000000000000000000000000000000000000000000000000)))
    eqs wt = true := by decide +kernel

end QED.FourLoop.QuenchedLoop.Num.Panel8

end
