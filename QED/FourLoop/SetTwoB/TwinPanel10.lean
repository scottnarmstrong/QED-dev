/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinPanel10Data
public import QED.Quadrature.ResidualFast

/-!
# The system in `u`: the tests on `[3/4, 7/8]`

The finite tests of the residual, of the coefficients of the system and of the growth constant.
The numbers are written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Path.Panel10

/-- The unit of the residual test. -/
def scale : ℕ := 2 ^ 412

theorem side_test : (Nat.ble 1 256 && Nat.ble 1 1000 &&
    Nat.ble 1 0x156f9766c3daed6a8fa03177a3d00483c1a8e017405847705deccb6400000 &&
    Nat.ble 1 16 &&
    Nat.ble 1 0x100000000000000000000000000000000 &&
    Nat.ble 1 scale && decide ((0 : ℤ) < 1) &&
    Nat.beq sol.length wt.length && noInh eqs) = true := by decide +kernel

theorem residual_test : rows 136 384 534 0 267 den sol sol eqs = true := by decide +kernel

theorem match_fast : matchFast 136 0x100000000000000000000000000000000
    208 16 256 326 (2 ^ 41)
    den eqs (pathDen ++ List.replicate 0 0) pathNum = true := by decide +kernel

theorem match_test : matchAll 136 0x100000000000000000000000000000000
    (192 + 1 * (16 : ℕ)) (1 * (16 : ℕ)) 256
    den eqs (pathDen ++ List.replicate 0 0) pathNum = true :=
  matchFast_sound (by norm_num) (by norm_num) match_fast

theorem quick_test : quickRate 359 347 192 1 256
    0x156f9766c3daed6a8fa03177a3d00483c1a8e017405847705deccb6400000
    86020 1000 wt (pathDen ++ List.replicate 0 0) pathNum 16 = true := by decide +kernel

theorem rate_test : rateAll 192 1 256
    0x156f9766c3daed6a8fa03177a3d00483c1a8e017405847705deccb6400000
    86020 1000 wt (pathDen ++ List.replicate 0 0) pathNum 16 = true :=
  rateAll_of_quick quick_test

theorem size_test : errAll (267 * (0x100000000000000000000000000000000 * scale))
    (3196861800321 *
      (2 ^ 372 * ((1 : ℤ).toNat * 16 *
      0x156f9766c3daed6a8fa03177a3d00483c1a8e017405847705deccb6400000)))
    eqs wt = true := by decide +kernel

end QED.ChainPilot.Twin.Space.Path.Panel10

end
