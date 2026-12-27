/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinPanel2Data
public import QED.Quadrature.ResidualFast

/-!
# The system in `u`: the tests on `[1/256, 1/128]`

The finite tests of the residual, of the coefficients of the system and of the growth constant.
The numbers are written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Path.Panel2

/-- The unit of the residual test. -/
def scale : ℕ := 2 ^ 412

theorem side_test : (Nat.ble 1 8192 && Nat.ble 1 1000 &&
    Nat.ble 1 (join 352 [
    0xbd18b76523938731ac5ce974575db4e671c299625a0f5aa15a68e7b9106c837d6e701fa7f6d5a85600000000,
    0xe880]) &&
    Nat.ble 1 16 &&
    Nat.ble 1 0x100000000000000000000000000000000 &&
    Nat.ble 1 scale && decide ((0 : ℤ) < 1) &&
    Nat.beq sol.length wt.length && noInh eqs) = true := by decide +kernel

theorem residual_test : rows 282 385 681 0 264 den sol sol eqs = true := by decide +kernel

theorem match_fast : matchFast 282 0x100000000000000000000000000000000
    48 16 8192 458 (2 ^ 41)
    den eqs (pathDen ++ List.replicate 0 0) pathNum = true := by decide +kernel

theorem match_test : matchAll 282 0x100000000000000000000000000000000
    (32 + 1 * (16 : ℕ)) (1 * (16 : ℕ)) 8192
    den eqs (pathDen ++ List.replicate 0 0) pathNum = true :=
  matchFast_sound (by norm_num) (by norm_num) match_fast

theorem quick_test : quickRate 532 520 32 1 8192
    (join 352 [
    0xbd18b76523938731ac5ce974575db4e671c299625a0f5aa15a68e7b9106c837d6e701fa7f6d5a85600000000,
    0xe880])
    1722304 1000 wt (pathDen ++ List.replicate 0 0) pathNum 16 = true := by decide +kernel

theorem rate_test : rateAll 32 1 8192
    (join 352 [
    0xbd18b76523938731ac5ce974575db4e671c299625a0f5aa15a68e7b9106c837d6e701fa7f6d5a85600000000,
    0xe880])
    1722304 1000 wt (pathDen ++ List.replicate 0 0) pathNum 16 = true :=
  rateAll_of_quick quick_test

theorem size_test : errAll (264 * (0x100000000000000000000000000000000 * scale))
    (1248455988742 *
      (2 ^ 372 * ((1 : ℤ).toNat * 16 *
      (join 352 [
    0xbd18b76523938731ac5ce974575db4e671c299625a0f5aa15a68e7b9106c837d6e701fa7f6d5a85600000000,
    0xe880]))))
    eqs wt = true := by decide +kernel

end QED.ChainPilot.Twin.Space.Path.Panel2

end
