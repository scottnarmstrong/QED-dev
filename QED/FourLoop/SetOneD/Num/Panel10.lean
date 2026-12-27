/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOneD.Num.Panel10Data
public import QED.Quadrature.ResidualFast

/-!
# The system in `y`: the tests on `[127/128, 255/256]`

The finite tests of the residual, of the coefficients of the system and of the growth constant.
The numbers are written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.FourLoop.QuenchedLoop.Num.Panel10

/-- The unit of the residual test. -/
def scale : ℕ := 2 ^ 400

theorem side_test : (Nat.ble 1 2048 && Nat.ble 1 1000 &&
    Nat.ble 1 (join 352 [
    0x25c3dd4cefdb825c8d24cad700000000000000000000000000000000000000000000000000000000000]) &&
    Nat.ble 1 4 &&
    Nat.ble 1 0x100000000000000000 &&
    Nat.ble 1 scale && decide ((0 : ℤ) < 1) &&
    Nat.beq sol.length wt.length && noInh eqs) = true := by decide +kernel

theorem residual_test : rows 277 365 655 0 248 den sol sol eqs = true := by decide +kernel

theorem match_fast : matchFast 277 0x100000000000000000
    2036 4 2048 431 (2 ^ 48)
    den eqs (systemDen ++ List.replicate 0 0) systemNum = true := by decide +kernel

theorem match_test : matchAll 277 0x100000000000000000
    (2032 + 1 * (4 : ℕ)) (1 * (4 : ℕ)) 2048
    den eqs (systemDen ++ List.replicate 0 0) systemNum = true :=
  matchFast_sound (by norm_num) (by norm_num) match_fast

theorem quick_test : quickRate 430 419 2032 1 2048
    (join 352 [
    0x25c3dd4cefdb825c8d24cad700000000000000000000000000000000000000000000000000000000000])
    1050629 1000 wt (systemDen ++ List.replicate 0 0) systemNum 4 = true := by decide +kernel

theorem rate_test : rateAll 2032 1 2048
    (join 352 [
    0x25c3dd4cefdb825c8d24cad700000000000000000000000000000000000000000000000000000000000])
    1050629 1000 wt (systemDen ++ List.replicate 0 0) systemNum 4 = true :=
  rateAll_of_quick quick_test

theorem size_test : errAll (248 * (0x100000000000000000 * scale))
    (1046960750279 *
      (2 ^ 360 * ((1 : ℤ).toNat * 4 *
      (join 352 [
    0x25c3dd4cefdb825c8d24cad700000000000000000000000000000000000000000000000000000000000]))))
    eqs wt = true := by decide +kernel

end QED.FourLoop.QuenchedLoop.Num.Panel10

end
