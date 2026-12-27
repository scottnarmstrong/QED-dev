/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinPanel3Data
public import QED.Quadrature.ResidualFast

/-!
# The system in `u`: the tests on `[1/128, 1/64]`

The finite tests of the residual, of the coefficients of the system and of the growth constant.
The numbers are written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Path.Panel3

/-- The unit of the residual test. -/
def scale : ℕ := 2 ^ 412

theorem side_test : (Nat.ble 1 4096 && Nat.ble 1 1000 &&
    Nat.ble 1 (join 352 [
    0x3f04b8ad7e4a6b08b5f753c633eb7f8c614892fb898432792ada34b91ca5a2bbe543cd25c3ee1580000000]) &&
    Nat.ble 1 16 &&
    Nat.ble 1 0x100000000000000000000000000000000 &&
    Nat.ble 1 scale && decide ((0 : ℤ) < 1) &&
    Nat.beq sol.length wt.length && noInh eqs) = true := by decide +kernel

theorem residual_test : rows 252 383 649 0 264 den sol sol eqs = true := by decide +kernel

theorem match_fast : matchFast 252 0x100000000000000000000000000000000
    48 16 4096 426 (2 ^ 41)
    den eqs (pathDen ++ List.replicate 0 0) pathNum = true := by decide +kernel

theorem match_test : matchAll 252 0x100000000000000000000000000000000
    (32 + 1 * (16 : ℕ)) (1 * (16 : ℕ)) 4096
    den eqs (pathDen ++ List.replicate 0 0) pathNum = true :=
  matchFast_sound (by norm_num) (by norm_num) match_fast

theorem quick_test : quickRate 497 485 32 1 4096
    (join 352 [
    0x3f04b8ad7e4a6b08b5f753c633eb7f8c614892fb898432792ada34b91ca5a2bbe543cd25c3ee1580000000])
    854437 1000 wt (pathDen ++ List.replicate 0 0) pathNum 16 = true := by decide +kernel

theorem rate_test : rateAll 32 1 4096
    (join 352 [
    0x3f04b8ad7e4a6b08b5f753c633eb7f8c614892fb898432792ada34b91ca5a2bbe543cd25c3ee1580000000])
    854437 1000 wt (pathDen ++ List.replicate 0 0) pathNum 16 = true :=
  rateAll_of_quick quick_test

theorem size_test : errAll (264 * (0x100000000000000000000000000000000 * scale))
    (575763614804 *
      (2 ^ 372 * ((1 : ℤ).toNat * 16 *
      (join 352 [
    0x3f04b8ad7e4a6b08b5f753c633eb7f8c614892fb898432792ada34b91ca5a2bbe543cd25c3ee1580000000]))))
    eqs wt = true := by decide +kernel

end QED.ChainPilot.Twin.Space.Path.Panel3

end
