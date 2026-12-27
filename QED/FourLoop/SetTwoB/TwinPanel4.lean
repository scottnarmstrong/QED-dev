/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinPanel4Data
public import QED.Quadrature.ResidualFast

/-!
# The system in `u`: the tests on `[1/64, 1/32]`

The finite tests of the residual, of the coefficients of the system and of the growth constant.
The numbers are written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Path.Panel4

/-- The unit of the residual test. -/
def scale : ℕ := 2 ^ 412

theorem side_test : (Nat.ble 1 2048 && Nat.ble 1 1000 &&
    Nat.ble 1 (join 352 [
    0x1242533da4a65d72b64005a89bd850ccf425a7938cc81e0acfa499a130c3d4b73cac3d90a0000000]) &&
    Nat.ble 1 16 &&
    Nat.ble 1 0x100000000000000000000000000000000 &&
    Nat.ble 1 scale && decide ((0 : ℤ) < 1) &&
    Nat.beq sol.length wt.length && noInh eqs) = true := by decide +kernel

theorem residual_test : rows 222 382 618 0 264 den sol sol eqs = true := by decide +kernel

theorem match_fast : matchFast 222 0x100000000000000000000000000000000
    48 16 2048 395 (2 ^ 41)
    den eqs (pathDen ++ List.replicate 0 0) pathNum = true := by decide +kernel

theorem match_test : matchAll 222 0x100000000000000000000000000000000
    (32 + 1 * (16 : ℕ)) (1 * (16 : ℕ)) 2048
    den eqs (pathDen ++ List.replicate 0 0) pathNum = true :=
  matchFast_sound (by norm_num) (by norm_num) match_fast

theorem quick_test : quickRate 461 449 32 1 2048
    (join 352 [
    0x1242533da4a65d72b64005a89bd850ccf425a7938cc81e0acfa499a130c3d4b73cac3d90a0000000])
    417951 1000 wt (pathDen ++ List.replicate 0 0) pathNum 16 = true := by decide +kernel

theorem rate_test : rateAll 32 1 2048
    (join 352 [
    0x1242533da4a65d72b64005a89bd850ccf425a7938cc81e0acfa499a130c3d4b73cac3d90a0000000])
    417951 1000 wt (pathDen ++ List.replicate 0 0) pathNum 16 = true :=
  rateAll_of_quick quick_test

theorem size_test : errAll (264 * (0x100000000000000000000000000000000 * scale))
    (248395220170 *
      (2 ^ 372 * ((1 : ℤ).toNat * 16 *
      (join 352 [
    0x1242533da4a65d72b64005a89bd850ccf425a7938cc81e0acfa499a130c3d4b73cac3d90a0000000]))))
    eqs wt = true := by decide +kernel

end QED.ChainPilot.Twin.Space.Path.Panel4

end
