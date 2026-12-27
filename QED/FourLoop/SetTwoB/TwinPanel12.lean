/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinPanel12Data
public import QED.Quadrature.ResidualFast

/-!
# The system in `u`: the tests on `[15/16, 31/32]`

The finite tests of the residual, of the coefficients of the system and of the growth constant.
The numbers are written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Path.Panel12

/-- The unit of the residual test. -/
def scale : ℕ := 2 ^ 412

theorem side_test : (Nat.ble 1 1024 && Nat.ble 1 1000 &&
    Nat.ble 1 0x117c1339c70b04eec5de434d9cd78bb37958268a9861cf1986ae256e0db9592b3ac000000 &&
    Nat.ble 1 16 &&
    Nat.ble 1 0x100000000000000000000000000000000 &&
    Nat.ble 1 scale && decide ((0 : ℤ) < 1) &&
    Nat.beq sol.length wt.length && noInh eqs) = true := by decide +kernel

theorem residual_test : rows 199 395 608 0 267 den sol sol eqs = true := by decide +kernel

theorem match_fast : matchFast 199 0x100000000000000000000000000000000
    976 16 1024 392 (2 ^ 41)
    den eqs (pathDen ++ List.replicate 0 0) pathNum = true := by decide +kernel

theorem match_test : matchAll 199 0x100000000000000000000000000000000
    (960 + 1 * (16 : ℕ)) (1 * (16 : ℕ)) 1024
    den eqs (pathDen ++ List.replicate 0 0) pathNum = true :=
  matchFast_sound (by norm_num) (by norm_num) match_fast

theorem quick_test : quickRate 431 419 960 1 1024
    0x117c1339c70b04eec5de434d9cd78bb37958268a9861cf1986ae256e0db9592b3ac000000
    370681 1000 wt (pathDen ++ List.replicate 0 0) pathNum 16 = true := by decide +kernel

theorem rate_test : rateAll 960 1 1024
    0x117c1339c70b04eec5de434d9cd78bb37958268a9861cf1986ae256e0db9592b3ac000000
    370681 1000 wt (pathDen ++ List.replicate 0 0) pathNum 16 = true :=
  rateAll_of_quick quick_test

theorem size_test : errAll (267 * (0x100000000000000000000000000000000 * scale))
    (48509963672023 *
      (2 ^ 372 * ((1 : ℤ).toNat * 16 *
      0x117c1339c70b04eec5de434d9cd78bb37958268a9861cf1986ae256e0db9592b3ac000000)))
    eqs wt = true := by decide +kernel

end QED.ChainPilot.Twin.Space.Path.Panel12

end
