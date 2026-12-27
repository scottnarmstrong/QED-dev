/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinPanel9Data
public import QED.Quadrature.ResidualFast

/-!
# The system in `u`: the tests on `[5/8, 3/4]`

The finite tests of the residual, of the coefficients of the system and of the growth constant.
The numbers are written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Path.Panel9

/-- The unit of the residual test. -/
def scale : ℕ := 2 ^ 412

theorem side_test : (Nat.ble 1 256 && Nat.ble 1 1000 &&
    Nat.ble 1 0x2159dfcbdfecb120fc3e7c33c55e39aea43b18189ef7a50fb6792a34c00000 &&
    Nat.ble 1 16 &&
    Nat.ble 1 0x100000000000000000000000000000000 &&
    Nat.ble 1 scale && decide ((0 : ℤ) < 1) &&
    Nat.beq sol.length wt.length && noInh eqs) = true := by decide +kernel

theorem residual_test : rows 133 379 525 0 193 den sol sol eqs = true := by decide +kernel

theorem match_fast : matchFast 133 0x100000000000000000000000000000000
    176 16 256 323 (2 ^ 41)
    den eqs (pathDen ++ List.replicate 0 0) pathNum = true := by decide +kernel

theorem match_test : matchAll 133 0x100000000000000000000000000000000
    (160 + 1 * (16 : ℕ)) (1 * (16 : ℕ)) 256
    den eqs (pathDen ++ List.replicate 0 0) pathNum = true :=
  matchFast_sound (by norm_num) (by norm_num) match_fast

theorem quick_test : quickRate 354 342 160 1 256
    0x2159dfcbdfecb120fc3e7c33c55e39aea43b18189ef7a50fb6792a34c00000
    38310 1000 wt (pathDen ++ List.replicate 0 0) pathNum 16 = true := by decide +kernel

theorem rate_test : rateAll 160 1 256
    0x2159dfcbdfecb120fc3e7c33c55e39aea43b18189ef7a50fb6792a34c00000
    38310 1000 wt (pathDen ++ List.replicate 0 0) pathNum 16 = true :=
  rateAll_of_quick quick_test

theorem size_test : errAll (193 * (0x100000000000000000000000000000000 * scale))
    (32738651596 *
      (2 ^ 372 * ((1 : ℤ).toNat * 16 *
      0x2159dfcbdfecb120fc3e7c33c55e39aea43b18189ef7a50fb6792a34c00000)))
    eqs wt = true := by decide +kernel

end QED.ChainPilot.Twin.Space.Path.Panel9

end
