/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinPanel6Data
public import QED.Quadrature.ResidualFast

/-!
# The system in `u`: the tests on `[1/16, 1/8]`

The finite tests of the residual, of the coefficients of the system and of the growth constant.
The numbers are written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Path.Panel6

/-- The unit of the residual test. -/
def scale : ℕ := 2 ^ 412

theorem side_test : (Nat.ble 1 512 && Nat.ble 1 1000 &&
    Nat.ble 1 0x21cb8bc97d5d007494a49a0cb200670c27bdfc2b3b74032d8ecc4209ac3f1000000 &&
    Nat.ble 1 16 &&
    Nat.ble 1 0x100000000000000000000000000000000 &&
    Nat.ble 1 scale && decide ((0 : ℤ) < 1) &&
    Nat.beq sol.length wt.length && noInh eqs) = true := by decide +kernel

theorem residual_test : rows 163 379 556 0 264 den sol sol eqs = true := by decide +kernel

theorem match_fast : matchFast 163 0x100000000000000000000000000000000
    48 16 512 335 (2 ^ 41)
    den eqs (pathDen ++ List.replicate 0 0) pathNum = true := by decide +kernel

theorem match_test : matchAll 163 0x100000000000000000000000000000000
    (32 + 1 * (16 : ℕ)) (1 * (16 : ℕ)) 512
    den eqs (pathDen ++ List.replicate 0 0) pathNum = true :=
  matchFast_sound (by norm_num) (by norm_num) match_fast

theorem quick_test : quickRate 390 378 32 1 512
    0x21cb8bc97d5d007494a49a0cb200670c27bdfc2b3b74032d8ecc4209ac3f1000000
    93580 1000 wt (pathDen ++ List.replicate 0 0) pathNum 16 = true := by decide +kernel

theorem rate_test : rateAll 32 1 512
    0x21cb8bc97d5d007494a49a0cb200670c27bdfc2b3b74032d8ecc4209ac3f1000000
    93580 1000 wt (pathDen ++ List.replicate 0 0) pathNum 16 = true :=
  rateAll_of_quick quick_test

theorem size_test : errAll (264 * (0x100000000000000000000000000000000 * scale))
    (67102557979 *
      (2 ^ 372 * ((1 : ℤ).toNat * 16 *
      0x21cb8bc97d5d007494a49a0cb200670c27bdfc2b3b74032d8ecc4209ac3f1000000)))
    eqs wt = true := by decide +kernel

end QED.ChainPilot.Twin.Space.Path.Panel6

end
