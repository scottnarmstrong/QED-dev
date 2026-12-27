/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinStartPanel0Data
public import QED.FourLoop.SetTwoB.TwinSpaceStartPanel
public import QED.Quadrature.ResidualFrom

/-!
# The system in `t`: the tests on `[20, 32]`

The finite tests of the residual, of the coefficients of the system and of the growth constant,
and the bound of the error. The numbers are written by a script.
-/

@[expose] public section

open Set QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Start.Panel0

/-- The unit of the residual test. -/
def scale : ℕ := 2 ^ 472

theorem scale_cast : (scale : ℝ) = 2 ^ 472 := by
  rw [scale, Nat.cast_pow, Nat.cast_ofNat]

theorem side_test : (Nat.ble 1 4 && Nat.ble 1 1000 &&
    Nat.ble 1 0x1fa97788424e8410 && Nat.ble 1 8 &&
    Nat.ble 1 0x3000000 && Nat.ble 1 scale && decide ((0 : ℤ) < 3) &&
    Nat.beq sol.length wt.length && noInh eqs) = true := by decide +kernel

theorem residual_test : rows 46 440 497 0 217 den sol sol eqs = true := by decide +kernel

theorem match_test : matchAll 46 0x3000000
    (80 + 3 * (8 : ℕ)) (3 * (8 : ℕ)) 4
    den eqs panelDen panelNum = true := by decide +kernel

theorem rate_test : rateAll 80 3 4
    0x1fa97788424e8410
    346 1000 wt panelDen panelNum 8 = true := by decide +kernel

theorem size_test : errAll (217 * (0x3000000 * scale))
    (123464308166099499 * (2 ^ 432 * ((3 : ℤ).toNat * 8 *
      0x1fa97788424e8410))) eqs wt = true := by decide +kernel

/-- **The panel `[20, 32]`.** An error at one point bounds the error at every point. -/
theorem error {e τ : ℝ} (hτ : τ ∈ Icc (20 : ℝ) 32)
    (he : ∀ i, |wide 32 τ i - fn 440 432 sol (26 : ℝ) (6 : ℝ) τ i| ≤ (wt.getD i 0 : ℝ) * e) :
    ∀ t ∈ Icc (20 : ℝ) 32, ∀ i, |wide 32 t i - fn 440 432 sol (26 : ℝ) (6 : ℝ) t i| ≤
      (wt.getD i 0 : ℝ) * (Real.exp (519/125) *
        (e + 123464308166099499 / scale * 12)) := by
  have hm : mid 80 3 8 4 = (26 : ℝ) := by norm_num [mid]
  have hr : rad 3 8 4 = (6 : ℝ) := by norm_num [rad]
  have ha : (26 : ℝ) - 6 = 20 := by norm_num
  have hb : (26 : ℝ) + 6 = 32 := by norm_num
  have key := panel_from (N := 56) (Y := wide 32) (e := e) (τ := τ) (p := 432) (n := 217)
    (g := 0x3000000) (dd := scale) (dn := 123464308166099499)
    (A := 80) (H := 3) (m := 4) (s := 8) (δ := 0x1fa97788424e8410) rfl (fun t ht => ?_)
    side_test residual_test match_test rate_test size_test
    (by rwa [hm, hr, ha, hb]) (by rwa [hm, hr])
  · rw [hm, hr, ha, hb] at key
    intro t ht i
    refine (key t ht i).trans (le_of_eq ?_)
    generalize (scale : ℝ) = z
    norm_num
  · rw [hm, hr, ha, hb] at ht
    exact wide_system (by norm_num [base]) (lt_of_lt_of_le (by norm_num [base]) ht.1)

end QED.ChainPilot.Twin.Space.Start.Panel0

end
