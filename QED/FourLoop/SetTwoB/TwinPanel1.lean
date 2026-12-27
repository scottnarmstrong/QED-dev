/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinPanel1Data
public import QED.Quadrature.ResidualFast

/-!
# The system in `u`: the tests on `[1/512, 1/256]`

The finite tests of the residual, of the coefficients of the system and of the growth constant.
The numbers are written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Path.Panel1

/-- The unit of the residual test. -/
def scale : ℕ := 2 ^ 412

theorem side_test : (Nat.ble 1 16384 && Nat.ble 1 1000 &&
    Nat.ble 1 (join 352 [
    0xe168e33bcfd5af71b601cddd801615ab0e271149dfa21a2f9470cc5e0c47dea453a832a9f186215800000000,
    0x37b6ba9aeaf]) &&
    Nat.ble 1 16 &&
    Nat.ble 1 0x100000000000000000000000000000000 &&
    Nat.ble 1 scale && decide ((0 : ℤ) < 1) &&
    Nat.beq sol.length wt.length && noInh eqs) = true := by decide +kernel

theorem residual_test : rows 312 386 712 0 264 den sol sol eqs = true := by decide +kernel

theorem match_fast : matchFast 312 0x100000000000000000000000000000000
    48 16 16384 490 (2 ^ 41)
    den eqs (pathDen ++ List.replicate 0 0) pathNum = true := by decide +kernel

theorem match_test : matchAll 312 0x100000000000000000000000000000000
    (32 + 1 * (16 : ℕ)) (1 * (16 : ℕ)) 16384
    den eqs (pathDen ++ List.replicate 0 0) pathNum = true :=
  matchFast_sound (by norm_num) (by norm_num) match_fast

theorem quick_test : quickRate 568 556 32 1 16384
    (join 352 [
    0xe168e33bcfd5af71b601cddd801615ab0e271149dfa21a2f9470cc5e0c47dea453a832a9f186215800000000,
    0x37b6ba9aeaf])
    3456389 1000 wt (pathDen ++ List.replicate 0 0) pathNum 16 = true := by decide +kernel

theorem rate_test : rateAll 32 1 16384
    (join 352 [
    0xe168e33bcfd5af71b601cddd801615ab0e271149dfa21a2f9470cc5e0c47dea453a832a9f186215800000000,
    0x37b6ba9aeaf])
    3456389 1000 wt (pathDen ++ List.replicate 0 0) pathNum 16 = true :=
  rateAll_of_quick quick_test

theorem size_test : errAll (264 * (0x100000000000000000000000000000000 * scale))
    (2605005446892 *
      (2 ^ 372 * ((1 : ℤ).toNat * 16 *
      (join 352 [
    0xe168e33bcfd5af71b601cddd801615ab0e271149dfa21a2f9470cc5e0c47dea453a832a9f186215800000000,
    0x37b6ba9aeaf]))))
    eqs wt = true := by decide +kernel

end QED.ChainPilot.Twin.Space.Path.Panel1

end
