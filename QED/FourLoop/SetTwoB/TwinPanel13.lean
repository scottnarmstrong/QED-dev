/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinPanel13Data
public import QED.Quadrature.ResidualFast

/-!
# The system in `u`: the tests on `[31/32, 63/64]`

The finite tests of the residual, of the coefficients of the system and of the growth constant.
The numbers are written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Path.Panel13

/-- The unit of the residual test. -/
def scale : ℕ := 2 ^ 412

theorem side_test : (Nat.ble 1 2048 && Nat.ble 1 1000 &&
    Nat.ble 1 (join 352 [
    0xa9b2a72a8459bae2753eb403ccdb5497f25793f8afc8e1a253a32109910c814d98448eb0000000]) &&
    Nat.ble 1 16 &&
    Nat.ble 1 0x100000000000000000000000000000000 &&
    Nat.ble 1 scale && decide ((0 : ℤ) < 1) &&
    Nat.beq sol.length wt.length && noInh eqs) = true := by decide +kernel

theorem residual_test : rows 229 401 644 0 267 den sol sol eqs = true := by decide +kernel

theorem match_fast : matchFast 229 0x100000000000000000000000000000000
    2000 16 2048 424 (2 ^ 41)
    den eqs (pathDen ++ List.replicate 0 0) pathNum = true := by decide +kernel

theorem match_test : matchAll 229 0x100000000000000000000000000000000
    (1984 + 1 * (16 : ℕ)) (1 * (16 : ℕ)) 2048
    den eqs (pathDen ++ List.replicate 0 0) pathNum = true :=
  matchFast_sound (by norm_num) (by norm_num) match_fast

theorem quick_test : quickRate 467 455 1984 1 2048
    (join 352 [
    0xa9b2a72a8459bae2753eb403ccdb5497f25793f8afc8e1a253a32109910c814d98448eb0000000])
    744966 1000 wt (pathDen ++ List.replicate 0 0) pathNum 16 = true := by decide +kernel

theorem rate_test : rateAll 1984 1 2048
    (join 352 [
    0xa9b2a72a8459bae2753eb403ccdb5497f25793f8afc8e1a253a32109910c814d98448eb0000000])
    744966 1000 wt (pathDen ++ List.replicate 0 0) pathNum 16 = true :=
  rateAll_of_quick quick_test

theorem size_test : errAll (267 * (0x100000000000000000000000000000000 * scale))
    (151853823491417 *
      (2 ^ 372 * ((1 : ℤ).toNat * 16 *
      (join 352 [
    0xa9b2a72a8459bae2753eb403ccdb5497f25793f8afc8e1a253a32109910c814d98448eb0000000]))))
    eqs wt = true := by decide +kernel

end QED.ChainPilot.Twin.Space.Path.Panel13

end
