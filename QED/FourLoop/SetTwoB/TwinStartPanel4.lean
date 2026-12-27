/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinStartPanel4Data
public import QED.FourLoop.SetTwoB.TwinSpaceStartPanel
public import QED.Quadrature.ResidualFrom

/-!
# The system in `t`: the tests on `[8/3, 4]`

The finite tests of the residual, of the coefficients of the system and of the growth constant,
and the bound of the error. The numbers are written by a script.
-/

@[expose] public section

open Set QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Start.Panel4

/-- The unit of the residual test. -/
def scale : ℕ := 2 ^ 472

theorem scale_cast : (scale : ℝ) = 2 ^ 472 := by
  rw [scale, Nat.cast_pow, Nat.cast_ofNat]

theorem side_test : (Nat.ble 1 12 && Nat.ble 1 1000 &&
    Nat.ble 1 0xa160258b5c7a10 && Nat.ble 1 8 &&
    Nat.ble 1 0x51000000 && Nat.ble 1 scale && decide ((0 : ℤ) < 1) &&
    Nat.beq sol.length wt.length && noInh eqs) = true := by decide +kernel

theorem residual_test : rows 34 440 486 0 277 den sol sol eqs = true := by decide +kernel

theorem match_test : matchAll 34 0x51000000
    (32 + 1 * (8 : ℕ)) (1 * (8 : ℕ)) 12
    den eqs panelDen panelNum = true := by decide +kernel

theorem rate_test : rateAll 32 1 12
    0xa160258b5c7a10
    4292 1000 wt panelDen panelNum 8 = true := by decide +kernel

theorem size_test : errAll (277 * (0x51000000 * scale))
    (313081041432898514 * (2 ^ 432 * ((1 : ℤ).toNat * 8 *
      0xa160258b5c7a10))) eqs wt = true := by decide +kernel

/-- **The panel `[8/3, 4]`.** An error at one point bounds the error at every point. -/
theorem error {e τ : ℝ} (hτ : τ ∈ Icc (8/3 : ℝ) 4)
    (he : ∀ i, |wide 32 τ i - fn 440 432 sol (10/3 : ℝ) (2/3 : ℝ) τ i| ≤ (wt.getD i 0 : ℝ) * e) :
    ∀ t ∈ Icc (8/3 : ℝ) 4, ∀ i, |wide 32 t i - fn 440 432 sol (10/3 : ℝ) (2/3 : ℝ) t i| ≤
      (wt.getD i 0 : ℝ) * (Real.exp (2146/375) *
        (e + 313081041432898514 / scale * (4/3))) := by
  have hm : mid 32 1 8 12 = (10/3 : ℝ) := by norm_num [mid]
  have hr : rad 1 8 12 = (2/3 : ℝ) := by norm_num [rad]
  have ha : (10/3 : ℝ) - 2/3 = 8/3 := by norm_num
  have hb : (10/3 : ℝ) + 2/3 = 4 := by norm_num
  have key := panel_from (N := 56) (Y := wide 32) (e := e) (τ := τ) (p := 432) (n := 277)
    (g := 0x51000000) (dd := scale) (dn := 313081041432898514)
    (A := 32) (H := 1) (m := 12) (s := 8) (δ := 0xa160258b5c7a10) rfl (fun t ht => ?_)
    side_test residual_test match_test rate_test size_test
    (by rwa [hm, hr, ha, hb]) (by rwa [hm, hr])
  · rw [hm, hr, ha, hb] at key
    intro t ht i
    refine (key t ht i).trans (le_of_eq ?_)
    generalize (scale : ℝ) = z
    norm_num
  · rw [hm, hr, ha, hb] at ht
    exact wide_system (by norm_num [base]) (lt_of_lt_of_le (by norm_num [base]) ht.1)

end QED.ChainPilot.Twin.Space.Start.Panel4

end
