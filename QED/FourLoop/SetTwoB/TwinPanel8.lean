/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinPanel8Data
public import QED.Quadrature.ResidualFast

/-!
# The system in `u`: the tests on `[1/4, 5/8]`

The finite tests of the residual, of the coefficients of the system and of the growth constant.
The numbers are written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Path.Panel8

/-- The unit of the residual test. -/
def scale : ℕ := 2 ^ 412

theorem side_test : (Nat.ble 1 256 && Nat.ble 1 1000 &&
    Nat.ble 1 0xff6b043f142ed949100a448a160ffeaf95956aedb20d1d643e5e44e000000 &&
    Nat.ble 1 16 &&
    Nat.ble 1 0x5100000000000000000000000000000000 &&
    Nat.ble 1 scale && decide ((0 : ℤ) < 3) &&
    Nat.beq sol.length wt.length && noInh eqs) = true := by decide +kernel

theorem residual_test : rows 126 376 516 0 334 den sol sol eqs = true := by decide +kernel

theorem match_fast : matchFast 126 0x5100000000000000000000000000000000
    112 48 256 319 (2 ^ 41)
    den eqs (pathDen ++ List.replicate 0 0) pathNum = true := by decide +kernel

theorem match_test : matchAll 126 0x5100000000000000000000000000000000
    (64 + 3 * (16 : ℕ)) (3 * (16 : ℕ)) 256
    den eqs (pathDen ++ List.replicate 0 0) pathNum = true :=
  matchFast_sound (by norm_num) (by norm_num) match_fast

theorem quick_test : quickRate 350 338 64 3 256
    0xff6b043f142ed949100a448a160ffeaf95956aedb20d1d643e5e44e000000
    34656 1000 wt (pathDen ++ List.replicate 0 0) pathNum 16 = true := by decide +kernel

theorem rate_test : rateAll 64 3 256
    0xff6b043f142ed949100a448a160ffeaf95956aedb20d1d643e5e44e000000
    34656 1000 wt (pathDen ++ List.replicate 0 0) pathNum 16 = true :=
  rateAll_of_quick quick_test

theorem size_test : errAll (334 * (0x5100000000000000000000000000000000 * scale))
    (9477598359 *
      (2 ^ 372 * ((3 : ℤ).toNat * 16 *
      0xff6b043f142ed949100a448a160ffeaf95956aedb20d1d643e5e44e000000)))
    eqs wt = true := by decide +kernel

end QED.ChainPilot.Twin.Space.Path.Panel8

end
