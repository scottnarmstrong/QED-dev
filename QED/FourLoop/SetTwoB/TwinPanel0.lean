/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinPanel0Data
public import QED.Quadrature.ResidualFast

/-!
# The system in `u`: the tests on `[1/1024, 1/512]`

The finite tests of the residual, of the coefficients of the system and of the growth constant.
The numbers are written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Path.Panel0

/-- The unit of the residual test. -/
def scale : ℕ := 2 ^ 412

theorem side_test : (Nat.ble 1 32768 && Nat.ble 1 1000 &&
    Nat.ble 1 (join 352 [
    0xc79dd47426ed7f32e915249708b2680596c36372b89c0797349ab67149dce3f927e0b1e9f794856000000000,
    0xda1186e313e4b3caa]) &&
    Nat.ble 1 16 &&
    Nat.ble 1 0x100000000000000000000000000000000 &&
    Nat.ble 1 scale && decide ((0 : ℤ) < 1) &&
    Nat.beq sol.length wt.length && noInh eqs) = true := by decide +kernel

theorem residual_test : rows 342 387 743 0 264 den sol sol eqs = true := by decide +kernel

theorem match_fast : matchFast 342 0x100000000000000000000000000000000
    48 16 32768 522 (2 ^ 41)
    den eqs (pathDen ++ List.replicate 0 0) pathNum = true := by decide +kernel

theorem match_test : matchAll 342 0x100000000000000000000000000000000
    (32 + 1 * (16 : ℕ)) (1 * (16 : ℕ)) 32768
    den eqs (pathDen ++ List.replicate 0 0) pathNum = true :=
  matchFast_sound (by norm_num) (by norm_num) match_fast

theorem quick_test : quickRate 602 590 32 1 32768
    (join 352 [
    0xc79dd47426ed7f32e915249708b2680596c36372b89c0797349ab67149dce3f927e0b1e9f794856000000000,
    0xda1186e313e4b3caa])
    7250899 1000 wt (pathDen ++ List.replicate 0 0) pathNum 16 = true := by decide +kernel

theorem rate_test : rateAll 32 1 32768
    (join 352 [
    0xc79dd47426ed7f32e915249708b2680596c36372b89c0797349ab67149dce3f927e0b1e9f794856000000000,
    0xda1186e313e4b3caa])
    7250899 1000 wt (pathDen ++ List.replicate 0 0) pathNum 16 = true :=
  rateAll_of_quick quick_test

theorem size_test : errAll (264 * (0x100000000000000000000000000000000 * scale))
    (5324369264065 *
      (2 ^ 372 * ((1 : ℤ).toNat * 16 *
      (join 352 [
    0xc79dd47426ed7f32e915249708b2680596c36372b89c0797349ab67149dce3f927e0b1e9f794856000000000,
    0xda1186e313e4b3caa]))))
    eqs wt = true := by decide +kernel

end QED.ChainPilot.Twin.Space.Path.Panel0

end
