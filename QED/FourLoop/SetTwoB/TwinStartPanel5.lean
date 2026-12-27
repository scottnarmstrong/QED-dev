/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinStartPanel5Data
public import QED.FourLoop.SetTwoB.TwinSpaceStartPanel
public import QED.Quadrature.ResidualFrom

/-!
# The system in `t`: the tests on `[2, 8/3]`

The finite tests of the residual, of the coefficients of the system and of the growth constant,
and the bound of the error. The numbers are written by a script.
-/

@[expose] public section

open Set QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Start.Panel5

/-- The unit of the residual test. -/
def scale : ℕ := 2 ^ 472

theorem scale_cast : (scale : ℝ) = 2 ^ 472 := by
  rw [scale, Nat.cast_pow, Nat.cast_ofNat]

theorem side_test : (Nat.ble 1 24 && Nat.ble 1 1000 &&
    Nat.ble 1 0x1da1ff2502e56f10 && Nat.ble 1 8 &&
    Nat.ble 1 0x288000000 && Nat.ble 1 scale && decide ((0 : ℤ) < 1) &&
    Nat.beq sol.length wt.length && noInh eqs) = true := by decide +kernel

theorem residual_test : rows 37 440 489 0 277 den sol sol eqs = true := by decide +kernel

theorem match_test : matchAll 37 0x288000000
    (48 + 1 * (8 : ℕ)) (1 * (8 : ℕ)) 24
    den eqs panelDen panelNum = true := by decide +kernel

theorem rate_test : rateAll 48 1 24
    0x1da1ff2502e56f10
    8449 1000 wt panelDen panelNum 8 = true := by decide +kernel

theorem size_test : errAll (277 * (0x288000000 * scale))
    (284165032003259289 * (2 ^ 432 * ((1 : ℤ).toNat * 8 *
      0x1da1ff2502e56f10))) eqs wt = true := by decide +kernel

/-- **The panel `[2, 8/3]`.** An error at one point bounds the error at every point. -/
theorem error {e τ : ℝ} (hτ : τ ∈ Icc (2 : ℝ) (8/3))
    (he : ∀ i, |wide 32 τ i - fn 440 432 sol (7/3 : ℝ) (1/3 : ℝ) τ i| ≤ (wt.getD i 0 : ℝ) * e) :
    ∀ t ∈ Icc (2 : ℝ) (8/3), ∀ i, |wide 32 t i - fn 440 432 sol (7/3 : ℝ) (1/3 : ℝ) t i| ≤
      (wt.getD i 0 : ℝ) * (Real.exp (8449/1500) *
        (e + 284165032003259289 / scale * (2/3))) := by
  have hm : mid 48 1 8 24 = (7/3 : ℝ) := by norm_num [mid]
  have hr : rad 1 8 24 = (1/3 : ℝ) := by norm_num [rad]
  have ha : (7/3 : ℝ) - 1/3 = 2 := by norm_num
  have hb : (7/3 : ℝ) + 1/3 = 8/3 := by norm_num
  have key := panel_from (N := 56) (Y := wide 32) (e := e) (τ := τ) (p := 432) (n := 277)
    (g := 0x288000000) (dd := scale) (dn := 284165032003259289)
    (A := 48) (H := 1) (m := 24) (s := 8) (δ := 0x1da1ff2502e56f10) rfl (fun t ht => ?_)
    side_test residual_test match_test rate_test size_test
    (by rwa [hm, hr, ha, hb]) (by rwa [hm, hr])
  · rw [hm, hr, ha, hb] at key
    intro t ht i
    refine (key t ht i).trans (le_of_eq ?_)
    generalize (scale : ℝ) = z
    norm_num
  · rw [hm, hr, ha, hb] at ht
    exact wide_system (by norm_num [base]) (lt_of_lt_of_le (by norm_num [base]) ht.1)

end QED.ChainPilot.Twin.Space.Start.Panel5

end
