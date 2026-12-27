/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinPanel7Data
public import QED.Quadrature.ResidualFast

/-!
# The system in `u`: the tests on `[1/8, 1/4]`

The finite tests of the residual, of the coefficients of the system and of the growth constant.
The numbers are written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Path.Panel7

/-- The unit of the residual test. -/
def scale : ℕ := 2 ^ 412

theorem side_test : (Nat.ble 1 256 && Nat.ble 1 1000 &&
    Nat.ble 1 0xce3892757baf63d5c84f3128e02ce5a5f735ee199ff973d81d2bb3800000 &&
    Nat.ble 1 16 &&
    Nat.ble 1 0x100000000000000000000000000000000 &&
    Nat.ble 1 scale && decide ((0 : ℤ) < 1) &&
    Nat.beq sol.length wt.length && noInh eqs) = true := by decide +kernel

theorem residual_test : rows 133 377 524 0 264 den sol sol eqs = true := by decide +kernel

theorem match_fast : matchFast 133 0x100000000000000000000000000000000
    48 16 256 308 (2 ^ 41)
    den eqs (pathDen ++ List.replicate 0 0) pathNum = true := by decide +kernel

theorem match_test : matchAll 133 0x100000000000000000000000000000000
    (32 + 1 * (16 : ℕ)) (1 * (16 : ℕ)) 256
    den eqs (pathDen ++ List.replicate 0 0) pathNum = true :=
  matchFast_sound (by norm_num) (by norm_num) match_fast

theorem quick_test : quickRate 354 342 32 1 256
    0xce3892757baf63d5c84f3128e02ce5a5f735ee199ff973d81d2bb3800000
    47461 1000 wt (pathDen ++ List.replicate 0 0) pathNum 16 = true := by decide +kernel

theorem rate_test : rateAll 32 1 256
    0xce3892757baf63d5c84f3128e02ce5a5f735ee199ff973d81d2bb3800000
    47461 1000 wt (pathDen ++ List.replicate 0 0) pathNum 16 = true :=
  rateAll_of_quick quick_test

theorem size_test : errAll (264 * (0x100000000000000000000000000000000 * scale))
    (43986592353 *
      (2 ^ 372 * ((1 : ℤ).toNat * 16 *
      0xce3892757baf63d5c84f3128e02ce5a5f735ee199ff973d81d2bb3800000)))
    eqs wt = true := by decide +kernel

end QED.ChainPilot.Twin.Space.Path.Panel7

end
