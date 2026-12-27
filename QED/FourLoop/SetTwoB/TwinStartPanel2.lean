/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinStartPanel2Data
public import QED.FourLoop.SetTwoB.TwinSpaceStartPanel
public import QED.Quadrature.ResidualFrom

/-!
# The system in `t`: the tests on `[20/3, 12]`

The finite tests of the residual, of the coefficients of the system and of the growth constant,
and the bound of the error. The numbers are written by a script.
-/

@[expose] public section

open Set QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Start.Panel2

/-- The unit of the residual test. -/
def scale : ℕ := 2 ^ 472

theorem scale_cast : (scale : ℝ) = 2 ^ 472 := by
  rw [scale, Nat.cast_pow, Nat.cast_ofNat]

theorem side_test : (Nat.ble 1 3 && Nat.ble 1 1000 &&
    Nat.ble 1 0x79836b694450 && Nat.ble 1 8 &&
    Nat.ble 1 0x144000 && Nat.ble 1 scale && decide ((0 : ℤ) < 1) &&
    Nat.beq sol.length wt.length && noInh eqs) = true := by decide +kernel

theorem residual_test : rows 36 440 488 0 277 den sol sol eqs = true := by decide +kernel

theorem match_test : matchAll 36 0x144000
    (20 + 1 * (8 : ℕ)) (1 * (8 : ℕ)) 3
    den eqs panelDen panelNum = true := by decide +kernel

theorem rate_test : rateAll 20 1 3
    0x79836b694450
    1199 1000 wt panelDen panelNum 8 = true := by decide +kernel

theorem size_test : errAll (277 * (0x144000 * scale))
    (415786653992632258 * (2 ^ 432 * ((1 : ℤ).toNat * 8 *
      0x79836b694450))) eqs wt = true := by decide +kernel

/-- **The panel `[20/3, 12]`.** An error at one point bounds the error at every point. -/
theorem error {e τ : ℝ} (hτ : τ ∈ Icc (20/3 : ℝ) 12)
    (he : ∀ i, |wide 32 τ i - fn 440 432 sol (28/3 : ℝ) (8/3 : ℝ) τ i| ≤ (wt.getD i 0 : ℝ) * e) :
    ∀ t ∈ Icc (20/3 : ℝ) 12, ∀ i, |wide 32 t i - fn 440 432 sol (28/3 : ℝ) (8/3 : ℝ) t i| ≤
      (wt.getD i 0 : ℝ) * (Real.exp (2398/375) *
        (e + 415786653992632258 / scale * (16/3))) := by
  have hm : mid 20 1 8 3 = (28/3 : ℝ) := by norm_num [mid]
  have hr : rad 1 8 3 = (8/3 : ℝ) := by norm_num [rad]
  have ha : (28/3 : ℝ) - 8/3 = 20/3 := by norm_num
  have hb : (28/3 : ℝ) + 8/3 = 12 := by norm_num
  have key := panel_from (N := 56) (Y := wide 32) (e := e) (τ := τ) (p := 432) (n := 277)
    (g := 0x144000) (dd := scale) (dn := 415786653992632258)
    (A := 20) (H := 1) (m := 3) (s := 8) (δ := 0x79836b694450) rfl (fun t ht => ?_)
    side_test residual_test match_test rate_test size_test
    (by rwa [hm, hr, ha, hb]) (by rwa [hm, hr])
  · rw [hm, hr, ha, hb] at key
    intro t ht i
    refine (key t ht i).trans (le_of_eq ?_)
    generalize (scale : ℝ) = z
    norm_num
  · rw [hm, hr, ha, hb] at ht
    exact wide_system (by norm_num [base]) (lt_of_lt_of_le (by norm_num [base]) ht.1)

end QED.ChainPilot.Twin.Space.Start.Panel2

end
