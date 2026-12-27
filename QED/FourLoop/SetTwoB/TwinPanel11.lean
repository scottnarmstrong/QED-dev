/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinPanel11Data
public import QED.Quadrature.ResidualFast

/-!
# The system in `u`: the tests on `[7/8, 15/16]`

The finite tests of the residual, of the coefficients of the system and of the growth constant.
The numbers are written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Path.Panel11

/-- The unit of the residual test. -/
def scale : ℕ := 2 ^ 412

theorem side_test : (Nat.ble 1 512 && Nat.ble 1 1000 &&
    Nat.ble 1 0x17ae6cb1a344d04aa3f9f8783df0a20e8eaf4766db2908d698c298878be76000000 &&
    Nat.ble 1 16 &&
    Nat.ble 1 0x100000000000000000000000000000000 &&
    Nat.ble 1 scale && decide ((0 : ℤ) < 1) &&
    Nat.beq sol.length wt.length && noInh eqs) = true := by decide +kernel

theorem residual_test : rows 168 390 572 0 267 den sol sol eqs = true := by decide +kernel

theorem match_fast : matchFast 168 0x100000000000000000000000000000000
    464 16 512 359 (2 ^ 41)
    den eqs (pathDen ++ List.replicate 0 0) pathNum = true := by decide +kernel

theorem match_test : matchAll 168 0x100000000000000000000000000000000
    (448 + 1 * (16 : ℕ)) (1 * (16 : ℕ)) 512
    den eqs (pathDen ++ List.replicate 0 0) pathNum = true :=
  matchFast_sound (by norm_num) (by norm_num) match_fast

theorem quick_test : quickRate 395 383 448 1 512
    0x17ae6cb1a344d04aa3f9f8783df0a20e8eaf4766db2908d698c298878be76000000
    172403 1000 wt (pathDen ++ List.replicate 0 0) pathNum 16 = true := by decide +kernel

theorem rate_test : rateAll 448 1 512
    0x17ae6cb1a344d04aa3f9f8783df0a20e8eaf4766db2908d698c298878be76000000
    172403 1000 wt (pathDen ++ List.replicate 0 0) pathNum 16 = true :=
  rateAll_of_quick quick_test

theorem size_test : errAll (267 * (0x100000000000000000000000000000000 * scale))
    (16285855866436 *
      (2 ^ 372 * ((1 : ℤ).toNat * 16 *
      0x17ae6cb1a344d04aa3f9f8783df0a20e8eaf4766db2908d698c298878be76000000)))
    eqs wt = true := by decide +kernel

end QED.ChainPilot.Twin.Space.Path.Panel11

end
