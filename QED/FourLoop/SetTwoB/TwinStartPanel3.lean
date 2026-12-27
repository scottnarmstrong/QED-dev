/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinStartPanel3Data
public import QED.FourLoop.SetTwoB.TwinSpaceStartPanel
public import QED.Quadrature.ResidualFrom

/-!
# The system in `t`: the tests on `[4, 20/3]`

The finite tests of the residual, of the coefficients of the system and of the growth constant,
and the bound of the error. The numbers are written by a script.
-/

@[expose] public section

open Set QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Start.Panel3

/-- The unit of the residual test. -/
def scale : ℕ := 2 ^ 472

theorem scale_cast : (scale : ℝ) = 2 ^ 472 := by
  rw [scale, Nat.cast_pow, Nat.cast_ofNat]

theorem side_test : (Nat.ble 1 6 && Nat.ble 1 1000 &&
    Nat.ble 1 0x61ca47ef7d790 && Nat.ble 1 8 &&
    Nat.ble 1 0x5100000 && Nat.ble 1 scale && decide ((0 : ℤ) < 1) &&
    Nat.beq sol.length wt.length && noInh eqs) = true := by decide +kernel

theorem residual_test : rows 33 440 485 0 277 den sol sol eqs = true := by decide +kernel

theorem match_test : matchAll 33 0x5100000
    (24 + 1 * (8 : ℕ)) (1 * (8 : ℕ)) 6
    den eqs panelDen panelNum = true := by decide +kernel

theorem rate_test : rateAll 24 1 6
    0x61ca47ef7d790
    2220 1000 wt panelDen panelNum 8 = true := by decide +kernel

theorem size_test : errAll (277 * (0x5100000 * scale))
    (344435693344504391 * (2 ^ 432 * ((1 : ℤ).toNat * 8 *
      0x61ca47ef7d790))) eqs wt = true := by decide +kernel

/-- **The panel `[4, 20/3]`.** An error at one point bounds the error at every point. -/
theorem error {e τ : ℝ} (hτ : τ ∈ Icc (4 : ℝ) (20/3))
    (he : ∀ i, |wide 32 τ i - fn 440 432 sol (16/3 : ℝ) (4/3 : ℝ) τ i| ≤ (wt.getD i 0 : ℝ) * e) :
    ∀ t ∈ Icc (4 : ℝ) (20/3), ∀ i, |wide 32 t i - fn 440 432 sol (16/3 : ℝ) (4/3 : ℝ) t i| ≤
      (wt.getD i 0 : ℝ) * (Real.exp (148/25) *
        (e + 344435693344504391 / scale * (8/3))) := by
  have hm : mid 24 1 8 6 = (16/3 : ℝ) := by norm_num [mid]
  have hr : rad 1 8 6 = (4/3 : ℝ) := by norm_num [rad]
  have ha : (16/3 : ℝ) - 4/3 = 4 := by norm_num
  have hb : (16/3 : ℝ) + 4/3 = 20/3 := by norm_num
  have key := panel_from (N := 56) (Y := wide 32) (e := e) (τ := τ) (p := 432) (n := 277)
    (g := 0x5100000) (dd := scale) (dn := 344435693344504391)
    (A := 24) (H := 1) (m := 6) (s := 8) (δ := 0x61ca47ef7d790) rfl (fun t ht => ?_)
    side_test residual_test match_test rate_test size_test
    (by rwa [hm, hr, ha, hb]) (by rwa [hm, hr])
  · rw [hm, hr, ha, hb] at key
    intro t ht i
    refine (key t ht i).trans (le_of_eq ?_)
    generalize (scale : ℝ) = z
    norm_num
  · rw [hm, hr, ha, hb] at ht
    exact wide_system (by norm_num [base]) (lt_of_lt_of_le (by norm_num [base]) ht.1)

end QED.ChainPilot.Twin.Space.Start.Panel3

end
