/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinStartPanel1Data
public import QED.FourLoop.SetTwoB.TwinSpaceStartPanel
public import QED.Quadrature.ResidualFrom

/-!
# The system in `t`: the tests on `[12, 20]`

The finite tests of the residual, of the coefficients of the system and of the growth constant,
and the bound of the error. The numbers are written by a script.
-/

@[expose] public section

open Set QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Start.Panel1

/-- The unit of the residual test. -/
def scale : ℕ := 2 ^ 472

theorem scale_cast : (scale : ℝ) = 2 ^ 472 := by
  rw [scale, Nat.cast_pow, Nat.cast_ofNat]

theorem side_test : (Nat.ble 1 2 && Nat.ble 1 1000 &&
    Nat.ble 1 0xde0c623d8090 && Nat.ble 1 8 &&
    Nat.ble 1 0x100000 && Nat.ble 1 scale && decide ((0 : ℤ) < 1) &&
    Nat.beq sol.length wt.length && noInh eqs) = true := by decide +kernel

theorem residual_test : rows 37 439 488 0 235 den sol sol eqs = true := by decide +kernel

theorem match_test : matchAll 37 0x100000
    (24 + 1 * (8 : ℕ)) (1 * (8 : ℕ)) 2
    den eqs panelDen panelNum = true := by decide +kernel

theorem rate_test : rateAll 24 1 2
    0xde0c623d8090
    575 1000 wt panelDen panelNum 8 = true := by decide +kernel

theorem size_test : errAll (235 * (0x100000 * scale))
    (101680754163612963 * (2 ^ 432 * ((1 : ℤ).toNat * 8 *
      0xde0c623d8090))) eqs wt = true := by decide +kernel

/-- **The panel `[12, 20]`.** An error at one point bounds the error at every point. -/
theorem error {e τ : ℝ} (hτ : τ ∈ Icc (12 : ℝ) 20)
    (he : ∀ i, |wide 32 τ i - fn 439 432 sol (16 : ℝ) (4 : ℝ) τ i| ≤ (wt.getD i 0 : ℝ) * e) :
    ∀ t ∈ Icc (12 : ℝ) 20, ∀ i, |wide 32 t i - fn 439 432 sol (16 : ℝ) (4 : ℝ) t i| ≤
      (wt.getD i 0 : ℝ) * (Real.exp (23/5) *
        (e + 101680754163612963 / scale * 8)) := by
  have hm : mid 24 1 8 2 = (16 : ℝ) := by norm_num [mid]
  have hr : rad 1 8 2 = (4 : ℝ) := by norm_num [rad]
  have ha : (16 : ℝ) - 4 = 12 := by norm_num
  have hb : (16 : ℝ) + 4 = 20 := by norm_num
  have key := panel_from (N := 56) (Y := wide 32) (e := e) (τ := τ) (p := 432) (n := 235)
    (g := 0x100000) (dd := scale) (dn := 101680754163612963)
    (A := 24) (H := 1) (m := 2) (s := 8) (δ := 0xde0c623d8090) rfl (fun t ht => ?_)
    side_test residual_test match_test rate_test size_test
    (by rwa [hm, hr, ha, hb]) (by rwa [hm, hr])
  · rw [hm, hr, ha, hb] at key
    intro t ht i
    refine (key t ht i).trans (le_of_eq ?_)
    generalize (scale : ℝ) = z
    norm_num
  · rw [hm, hr, ha, hb] at ht
    exact wide_system (by norm_num [base]) (lt_of_lt_of_le (by norm_num [base]) ht.1)

end QED.ChainPilot.Twin.Space.Start.Panel1

end
