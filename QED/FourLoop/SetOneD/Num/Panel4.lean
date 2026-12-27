/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOneD.Num.Panel4Data
public import QED.Quadrature.ResidualFast

/-!
# The system in `y`: the tests on `[1/2, 3/4]`

The finite tests of the residual, of the coefficients of the system and of the growth constant.
The numbers are written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.FourLoop.QuenchedLoop.Num.Panel4

/-- The unit of the residual test. -/
def scale : ℕ := 2 ^ 400

theorem side_test : (Nat.ble 1 32 && Nat.ble 1 1000 &&
    Nat.ble 1 0x20a911ee76a4c000000000000000000000000000 &&
    Nat.ble 1 4 &&
    Nat.ble 1 0x100000000000000000 &&
    Nat.ble 1 scale && decide ((0 : ℤ) < 1) &&
    Nat.beq sol.length wt.length && noInh eqs) = true := by decide +kernel

theorem residual_test : rows 101 365 479 0 251 den sol sol eqs = true := by decide +kernel

theorem match_fast : matchFast 101 0x100000000000000000
    20 4 32 234 (2 ^ 48)
    den eqs (systemDen ++ List.replicate 0 0) systemNum = true := by decide +kernel

theorem match_test : matchAll 101 0x100000000000000000
    (16 + 1 * (4 : ℕ)) (1 * (4 : ℕ)) 32
    den eqs (systemDen ++ List.replicate 0 0) systemNum = true :=
  matchFast_sound (by norm_num) (by norm_num) match_fast

theorem quick_test : quickRate 234 223 16 1 32
    0x20a911ee76a4c000000000000000000000000000
    25340 1000 wt (systemDen ++ List.replicate 0 0) systemNum 4 = true := by decide +kernel

theorem rate_test : rateAll 16 1 32
    0x20a911ee76a4c000000000000000000000000000
    25340 1000 wt (systemDen ++ List.replicate 0 0) systemNum 4 = true :=
  rateAll_of_quick quick_test

theorem size_test : errAll (251 * (0x100000000000000000 * scale))
    (151968373021436 *
      (2 ^ 360 * ((1 : ℤ).toNat * 4 *
      0x20a911ee76a4c000000000000000000000000000)))
    eqs wt = true := by decide +kernel

end QED.FourLoop.QuenchedLoop.Num.Panel4

end
