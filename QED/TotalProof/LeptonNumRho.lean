/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.PiHatFour
public import QED.TotalProof.LeptonNumBase
public import QED.Chain.SetASpectral
public import QED.Polylog.LiN
import QED.Polylog.LiCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The fourth-order insertion at small argument

The first moment `∫₀¹ (δ/2) ρ⁽⁴⁾(δ) dδ = 41/162` of the Källén–Sabry function, by an explicit
antiderivative, and the resulting bound
`|s Π̂⁽⁴⁾(u) - (41/162) b (1-s)²| ≤ 54 c²/(s+c)` for `u = b (1-s)²/s` and `c = b/4`.
-/

public section

open Real MeasureTheory Set Filter Topology QED.ThreeLoop QED.Polylog QED.Chain

namespace QED.TotalProof.VPNum

/-! ### The first moment of `ρ⁽⁴⁾` -/

/-- The antiderivative of `(δ/2) ρ⁽⁴⁾(δ)`. -/
noncomputable def rhoPrim (δ : ℝ) : ℝ :=
  (1 - δ) * ((1 + δ) * (δ ^ 4 - 2 * δ ^ 2 - 11) / 72) *
      ((3 * log (1 + δ) - 3 * log 2 - 2 * log δ) * (log (1 + δ) - log (1 - δ)) +
        2 * (2 * Li 2 ((1 - δ) / (1 + δ)) + Li 2 (-((1 - δ) / (1 + δ))))) -
    11 / 36 * (Li 2 δ - Li 2 (-δ)) -
    δ * (3 * δ ^ 4 - 16 * δ ^ 2 + 33) / 108 * (3 * log (1 + δ) - 3 * log 2 - 2 * log δ) +
    (1 - δ) * ((17 * δ ^ 5 - 55 * δ ^ 4 - 154 * δ ^ 3 + 230 * δ ^ 2 + 113 * δ - 679) / 1728) *
      (log (1 + δ) - log (1 - δ)) -
    δ * (93 * δ ^ 4 - 296 * δ ^ 2 - 453) / 2592

theorem ksRho_eq_atoms {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    ksRho δ = (11 / 16 + 11 / 24 * δ ^ 2 - 7 / 48 * δ ^ 4 + (1 / 2 + δ ^ 2 / 3 - δ ^ 4 / 6) *
        (3 * log (1 + δ) - 3 * log 2 - 2 * log δ)) * (log (1 + δ) - log (1 - δ)) +
      δ * (5 / 8 - 3 / 8 * δ ^ 2 - (1 / 2 - δ ^ 2 / 6) *
        (6 * log 2 + 4 * log δ - 3 * (log (1 - δ) + log (1 + δ)))) +
      2 * (1 / 2 + δ ^ 2 / 3 - δ ^ 4 / 6) *
        (2 * Li 2 ((1 - δ) / (1 + δ)) + Li 2 (-((1 - δ) / (1 + δ)))) := by
  obtain ⟨h0, h1⟩ := hδ
  have hm : 0 < 1 - δ := by linarith
  have hp : 0 < 1 + δ := by linarith
  have e1 : log ((1 + δ) ^ 3 / (8 * δ ^ 2)) = 3 * log (1 + δ) - 3 * log 2 - 2 * log δ := by
    rw [log_div (by positivity) (by positivity), log_mul (by norm_num) (by positivity), log_pow,
      log_pow, show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
    push_cast; ring
  have e2 : log (64 * δ ^ 4 / (1 - δ ^ 2) ^ 3) =
      6 * log 2 + 4 * log δ - 3 * (log (1 - δ) + log (1 + δ)) := by
    rw [show 1 - δ ^ 2 = (1 - δ) * (1 + δ) by ring, log_div (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity), log_pow, log_pow, log_mul hm.ne' hp.ne',
      show (64 : ℝ) = 2 ^ 6 by norm_num, log_pow]
    push_cast; ring
  unfold ksRho
  rw [e1, e2, log_div hp.ne' hm.ne', Li_two]

theorem hasDerivAt_rhoPrim {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt rhoPrim (δ / 2 * ksRho δ) δ := by
  rw [ksRho_eq_atoms hδ]
  obtain ⟨h0, h1⟩ := hδ
  have hm : 0 < 1 - δ := by linarith
  have hp : 0 < 1 + δ := by linarith
  have hu := ksU_mem ⟨h0, h1⟩
  have da : HasDerivAt log (1 / δ) δ := by simpa using hasDerivAt_log h0.ne'
  have ip : HasDerivAt (fun x : ℝ => 1 + x) 1 δ := by simpa using (hasDerivAt_id' δ).const_add 1
  have im : HasDerivAt (fun x : ℝ => 1 - x) (-1) δ := by
    simpa using (hasDerivAt_id' δ).const_sub 1
  have dp := ip.log hp.ne'
  have dm := im.log hm.ne'
  have l1 : log (1 - (1 - δ) / (1 + δ)) = log 2 + log δ - log (1 + δ) := by
    rw [show 1 - (1 - δ) / (1 + δ) = 2 * δ / (1 + δ) by field_simp; ring,
      log_div (by positivity) hp.ne', log_mul two_ne_zero h0.ne']
  have l2 : log (1 - -((1 - δ) / (1 + δ))) = log 2 - log (1 + δ) := by
    rw [show 1 - -((1 - δ) / (1 + δ)) = 2 / (1 + δ) by field_simp; ring,
      log_div two_ne_zero hp.ne']
  have dv : HasDerivAt (fun x : ℝ => (1 - x) / (1 + x)) (-2 / (1 + δ) ^ 2) δ := by
    refine (im.div ip hp.ne').congr_deriv ?_
    ring
  have dU : HasDerivAt (fun x : ℝ => Li 2 ((1 - x) / (1 + x)))
      (-(log 2 + log δ - log (1 + δ)) * (-2 / ((1 - δ) * (1 + δ)))) δ :=
    hasDerivAt_Li_two_of dv (by rw [abs_of_pos hu.1]; exact hu.2) hu.1.ne' (by field_simp) l1
  have dV : HasDerivAt (fun x : ℝ => Li 2 (-((1 - x) / (1 + x))))
      (-(log 2 - log (1 + δ)) * (-2 / ((1 - δ) * (1 + δ)))) δ :=
    hasDerivAt_Li_two_of dv.fun_neg (by rw [abs_neg, abs_of_pos hu.1]; exact hu.2)
      (neg_ne_zero.2 hu.1.ne') (by field_simp) l2
  have dK : HasDerivAt (fun x : ℝ => Li 2 x) (-log (1 - δ) * (1 / δ)) δ :=
    hasDerivAt_Li_two_of (hasDerivAt_id' δ) (by rwa [abs_of_pos h0]) h0.ne' rfl rfl
  have dJ : HasDerivAt (fun x : ℝ => Li 2 (-x)) (-log (1 + δ) * (1 / δ)) δ :=
    hasDerivAt_Li_two_of (hasDerivAt_id' δ).fun_neg (by rwa [abs_neg, abs_of_pos h0])
      (neg_ne_zero.2 h0.ne') (by field_simp) (by rw [sub_neg_eq_add])
  have dx := ((dp.const_mul 3).sub_const (3 * log 2)).sub (da.const_mul 2)
  have dy := dp.sub dm
  have pw : ∀ n : ℕ, HasDerivAt (fun x : ℝ => x ^ n) (n * δ ^ (n - 1)) δ := fun n =>
    hasDerivAt_pow n δ
  have dq := im.mul ((ip.mul (((pw 4).sub ((pw 2).const_mul 2)).sub_const 11)).div_const 72)
  have dr := ((hasDerivAt_id' δ).mul ((((pw 4).const_mul 3).sub
    ((pw 2).const_mul 16)).add_const 33)).div_const 108
  have dt := im.mul ((((((((pw 5).const_mul 17).sub ((pw 4).const_mul 55)).sub
    ((pw 3).const_mul 154)).add ((pw 2).const_mul 230)).add
    ((hasDerivAt_id' δ).const_mul 113)).sub_const 679).div_const 1728)
  have dz := ((hasDerivAt_id' δ).mul ((((pw 4).const_mul 93).sub
    ((pw 2).const_mul 296)).sub_const 453)).div_const 2592
  have h := ((((dq.mul ((dx.mul dy).add (((dU.const_mul 2).add dV).const_mul 2))).sub
    ((dK.sub dJ).const_mul (11 / 36))).sub (dr.mul dx)).add (dt.mul dy)).sub dz
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply] at *
  clear dU dV dK dJ l1 l2
  generalize log δ = A at *
  generalize log (1 - δ) = B at *
  generalize log (1 + δ) = C at *
  generalize log 2 = D at *
  generalize Li 2 ((1 - δ) / (1 + δ)) = U at *
  generalize Li 2 (-((1 - δ) / (1 + δ))) = V at *
  have := h0.ne'
  have := hm.ne'
  have := hp.ne'
  field_simp
  push_cast
  ring

theorem tendsto_rhoPrim_zero : Tendsto rhoPrim (𝓝[>] 0) (𝓝 (-(11 / 144) * π ^ 2)) := by
  have hc : ∀ {f : ℝ → ℝ}, ContinuousAt f 0 → Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := fun hf =>
    hf.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have hXY := tendsto_mul_ksLog1_zero
  have hu : Tendsto (fun δ : ℝ => (1 - δ) / (1 + δ)) (𝓝[>] 0) (𝓝 1) := by
    have := hc (f := fun δ : ℝ => (1 - δ) / (1 + δ)) (by fun_prop (disch := norm_num))
    simpa using this
  have hU := tendsto_Li_comp le_rfl (by norm_num) hu
    (hev.mono fun δ hδ => ksU_mem_Icc (Ioo_subset_Icc_self hδ))
  have hV := tendsto_Li_comp le_rfl (by norm_num) hu.neg
    (hev.mono fun δ hδ => neg_ksU_mem_Icc (Ioo_subset_Icc_self hδ))
  have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hK := tendsto_Li_comp (k := 2) le_rfl (by norm_num) hid
    (hev.mono fun δ hδ => ⟨by linarith [hδ.1], hδ.2.le⟩)
  have hJ := tendsto_Li_comp (k := 2) le_rfl (by norm_num) hid.neg
    (hev.mono fun δ hδ => ⟨by linarith [hδ.2], by linarith [hδ.1]⟩)
  rw [Li_two, Li₂_one] at hU
  rw [Li_two, Li₂_neg_one] at hV
  have hdl : Tendsto (fun δ : ℝ => δ * log δ) (𝓝[>] 0) (𝓝 0) := tendsto_mul_log_comp hid
  have hq := hc (f := fun δ : ℝ => (1 - δ) * ((1 + δ) * (δ ^ 4 - 2 * δ ^ 2 - 11) / 72))
    (by fun_prop)
  have hr := hc (f := fun δ : ℝ => (3 * δ ^ 4 - 16 * δ ^ 2 + 33) / 108) (by fun_prop)
  have hrest := hc (f := fun δ : ℝ => -(δ * (3 * δ ^ 4 - 16 * δ ^ 2 + 33) / 108 *
      (3 * log (1 + δ) - 3 * log 2)) + (1 - δ) * ((17 * δ ^ 5 - 55 * δ ^ 4 - 154 * δ ^ 3 +
      230 * δ ^ 2 + 113 * δ - 679) / 1728) * (log (1 + δ) - log (1 - δ)) -
      δ * (93 * δ ^ 4 - 296 * δ ^ 2 - 453) / 2592) (by fun_prop (disch := norm_num))
  have h := (((hq.mul (hXY.add (((hU.const_mul 2).add hV).const_mul 2))).sub
    ((hK.sub hJ).const_mul (11 / 36))).add (hr.mul (hdl.const_mul 2))).add hrest
  refine (h.congr' ?_).trans_eq ?_
  · filter_upwards [hev] with δ hδ
    obtain ⟨h0, h1⟩ := hδ
    have hm : 0 < 1 - δ := by linarith
    have hp : 0 < 1 + δ := by linarith
    have e1 : log ((1 + δ) ^ 3 / (8 * δ ^ 2)) = 3 * log (1 + δ) - 3 * log 2 - 2 * log δ := by
      rw [log_div (by positivity) (by positivity), log_mul (by norm_num) (by positivity), log_pow,
        log_pow, show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
      push_cast; ring
    unfold rhoPrim
    rw [e1, log_div hp.ne' hm.ne', Li_two]
    ring
  · congr 1
    simp
    ring

theorem tendsto_rhoPrim_one :
    Tendsto rhoPrim (𝓝[<] 1) (𝓝 (41 / 162 - 11 / 144 * π ^ 2)) := by
  have hc : ∀ {f : ℝ → ℝ}, ContinuousAt f 1 → Tendsto f (𝓝[<] 1) (𝓝 (f 1)) := fun hf =>
    hf.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ δ in 𝓝[<] (1 : ℝ), δ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have hu : Tendsto (fun δ : ℝ => (1 - δ) / (1 + δ)) (𝓝[<] 1) (𝓝 0) := by
    have := hc (f := fun δ : ℝ => (1 - δ) / (1 + δ)) (by fun_prop (disch := norm_num))
    simpa using this
  have hU := tendsto_Li_comp (k := 2) le_rfl (by norm_num) hu
    (hev.mono fun δ hδ => ksU_mem_Icc (Ioo_subset_Icc_self hδ))
  have hV := tendsto_Li_comp (k := 2) le_rfl (by norm_num) hu.neg
    (hev.mono fun δ hδ => neg_ksU_mem_Icc (Ioo_subset_Icc_self hδ))
  have hid : Tendsto (fun δ : ℝ => δ) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hK := tendsto_Li_comp (k := 2) le_rfl (by norm_num) hid
    (hev.mono fun δ hδ => ⟨by linarith [hδ.1], hδ.2.le⟩)
  have hJ := tendsto_Li_comp (k := 2) le_rfl (by norm_num) hid.neg
    (hev.mono fun δ hδ => ⟨by linarith [hδ.2], by linarith [hδ.1]⟩)
  rw [Li_two, Li₂_one] at hK
  rw [Li_two, Li₂_neg_one] at hJ
  have hs : Tendsto (fun δ : ℝ => 1 - δ) (𝓝[<] 1) (𝓝 0) := by
    have := hc (f := fun δ : ℝ => 1 - δ) (by fun_prop)
    simpa using this
  have hdl : Tendsto (fun δ : ℝ => (1 - δ) * log (1 - δ)) (𝓝[<] 1) (𝓝 0) :=
    tendsto_mul_log_comp hs
  have hq := hc (f := fun δ : ℝ => (1 - δ) * ((1 + δ) * (δ ^ 4 - 2 * δ ^ 2 - 11) / 72))
    (by fun_prop)
  have hr := hc (f := fun δ : ℝ => (1 + δ) * (δ ^ 4 - 2 * δ ^ 2 - 11) / 72 *
      (3 * log (1 + δ) - 3 * log 2 - 2 * log δ) + (17 * δ ^ 5 - 55 * δ ^ 4 - 154 * δ ^ 3 +
      230 * δ ^ 2 + 113 * δ - 679) / 1728) (by fun_prop (disch := norm_num))
  have hrest := hc (f := fun δ : ℝ => (1 - δ) * ((1 + δ) * (δ ^ 4 - 2 * δ ^ 2 - 11) / 72 *
      (3 * log (1 + δ) - 3 * log 2 - 2 * log δ) + (17 * δ ^ 5 - 55 * δ ^ 4 - 154 * δ ^ 3 +
      230 * δ ^ 2 + 113 * δ - 679) / 1728) * log (1 + δ) -
      δ * (3 * δ ^ 4 - 16 * δ ^ 2 + 33) / 108 * (3 * log (1 + δ) - 3 * log 2 - 2 * log δ) -
      δ * (93 * δ ^ 4 - 296 * δ ^ 2 - 453) / 2592) (by fun_prop (disch := norm_num))
  have h := (((hq.mul (((hU.const_mul 2).add hV).const_mul 2)).sub
    ((hK.sub hJ).const_mul (11 / 36))).sub (hr.mul hdl)).add hrest
  refine (h.congr' ?_).trans_eq ?_
  · filter_upwards with δ
    unfold rhoPrim
    rw [Li_two]
    ring
  · congr 1
    norm_num
    ring

/-- `∫₀¹ (δ/2) ρ⁽⁴⁾(δ) dδ = 41/162`: the slope of `Π̂⁽⁴⁾` at `0`. -/
theorem integral_rho_moment :
    IntervalIntegrable (fun δ => δ / 2 * ksRho δ) volume 0 1 ∧
      ∫ δ in (0 : ℝ)..1, δ / 2 * ksRho δ = 41 / 162 := by
  have hi : IntervalIntegrable (fun δ => δ / 2 * ksRho δ) volume 0 1 := by
    have : IntervalIntegrable ksRho volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 integrableOn_ksRho
    exact this.continuousOn_mul (by fun_prop)
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun x hx => hasDerivAt_rhoPrim hx) hi tendsto_rhoPrim_zero tendsto_rhoPrim_one]
  ring

theorem integral_abs_rho_le : ∫ δ in (0 : ℝ)..1, |ksRho δ| ≤ 27 := by
  have hi : IntervalIntegrable ksRho volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 integrableOn_ksRho
  have h1 : IntervalIntegrable (fun δ : ℝ => log (1 - δ)) volume 0 1 := by
    have := (intervalIntegral.intervalIntegrable_log' (a := 1) (b := 0)).comp_sub_left 1
    simpa using this
  have h0 : IntervalIntegrable (fun δ : ℝ => log δ) volume 0 1 :=
    intervalIntegral.intervalIntegrable_log'
  have v0 : ∫ δ in (0 : ℝ)..1, log δ = -1 := by rw [integral_log]; simp
  have v1 : ∫ δ in (0 : ℝ)..1, log (1 - δ) = -1 := by
    rw [intervalIntegral.integral_comp_sub_left (fun x => log x) (1 : ℝ)]
    simp
  calc ∫ δ in (0 : ℝ)..1, |ksRho δ| ≤
      ∫ δ in (0 : ℝ)..1, (22 - 2 * log δ - 3 * log (1 - δ)) :=
        intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hi.abs intervalIntegrable_ksMajorant
          fun δ hδ => abs_ksRho_le hδ
    _ = 27 := by
        rw [intervalIntegral.integral_sub (intervalIntegrable_const.sub (h0.const_mul 2))
          (h1.const_mul 3), intervalIntegral.integral_sub intervalIntegrable_const (h0.const_mul 2),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, v0, v1]
        norm_num

/-! ### The insertion -/

theorem piHatFour_eq : piHatFour = piHat4 := rfl

/-- The fourth-order insertion against its linear part. -/
theorem abs_insertion_sub_le {b s : ℝ} (hb : 0 < b) (hs : s ∈ Ioo (0 : ℝ) 1) :
    |s * piHatFour (phU b s) - 41 / 162 * (b * (1 - s) ^ 2)| ≤
      54 * ((b / 4) ^ 2 / (s + b / 4)) := by
  obtain ⟨hs0, hs1⟩ := hs
  have hu := phU_nonneg hb.le hs0
  have hw : s * phU b s = b * (1 - s) ^ 2 := by unfold phU; field_simp
  obtain ⟨hi, hv⟩ := integral_rho_moment
  have hiρ : IntervalIntegrable ksRho volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 integrableOn_ksRho
  have e : s * piHatFour (phU b s) - 41 / 162 * (b * (1 - s) ^ 2) =
      ∫ δ in (0 : ℝ)..1, (s * (2 * δ / (1 - δ ^ 2) * ksRho δ *
        (phU b s / (phU b s + 4 / (1 - δ ^ 2)))) - b * (1 - s) ^ 2 * (δ / 2 * ksRho δ)) := by
    rw [intervalIntegral.integral_sub ((intervalIntegrable_piHat4_integrand hu).const_mul s)
      (hi.const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hv, piHatFour_eq]
    unfold piHat4
    ring
  set K := (b / 4) ^ 2 / (s + b / 4) with hK
  have hK0 : 0 ≤ K := by positivity
  have hb1 : ∀ δ ∈ Ioo (0 : ℝ) 1, ‖s * (2 * δ / (1 - δ ^ 2) * ksRho δ *
        (phU b s / (phU b s + 4 / (1 - δ ^ 2)))) - b * (1 - s) ^ 2 * (δ / 2 * ksRho δ)‖ ≤
      2 * K * |ksRho δ| := by
    intro δ hδ
    obtain ⟨h0, h1⟩ := hδ
    have hq : 0 < 1 - δ ^ 2 := by nlinarith
    have hq1 : 1 - δ ^ 2 ≤ 1 := by nlinarith
    rw [← hw]
    generalize phU b s = u at *
    have hq2 : 0 ≤ u * (1 - δ ^ 2) := by positivity
    have e : s * (2 * δ / (1 - δ ^ 2) * ksRho δ * (u / (u + 4 / (1 - δ ^ 2)))) -
        s * u * (δ / 2 * ksRho δ) =
        -(δ * (s * u) * (u * (1 - δ ^ 2)) / (2 * (u * (1 - δ ^ 2) + 4))) * ksRho δ := by
      have : u * (1 - δ ^ 2) + 4 ≠ 0 := by positivity
      have : u + 4 / (1 - δ ^ 2) ≠ 0 := by positivity
      field_simp
      ring
    rw [e, norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_of_nonneg (by positivity), hK]
    have hs2 : (1 - s) ^ 2 ≤ 1 := by nlinarith
    have hwb : s * u ≤ b := by rw [hw]; nlinarith
    generalize 1 - δ ^ 2 = q at *
    have h2 : s * (u * q) ≤ b := by nlinarith
    have h3 : u * q / (u * q + 4) ≤ b / 4 / (s + b / 4) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h4 : δ * (s * u) ≤ b := by nlinarith [mul_nonneg hs0.le hu]
    calc δ * (s * u) * (u * q) / (2 * (u * q + 4)) = δ * (s * u) / 2 * (u * q / (u * q + 4)) := by
          field_simp
      _ ≤ b / 2 * (b / 4 / (s + b / 4)) := by gcongr
      _ = 2 * ((b / 4) ^ 2 / (s + b / 4)) := by ring
  rw [e, ← Real.norm_eq_abs, intervalIntegral.integral_of_le zero_le_one]
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
    (hiρ.abs.const_mul (2 * K))
  refine (norm_integral_le_of_norm_le hint ?_).trans ?_
  · filter_upwards [ae_mem_Ioo_Ioc] with δ hδ using hb1 δ hδ
  · rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul]
    nlinarith [mul_le_mul_of_nonneg_left integral_abs_rho_le hK0]

/-- `Π̂⁽⁴⁾` is continuous on `[0, ∞)`. -/
theorem continuousOn_piHatFour : ContinuousOn piHatFour (Ici 0) := by
  rw [piHatFour_eq]
  intro u₀ hu₀
  have hu₀ : 0 ≤ u₀ := hu₀
  have hiρ : IntervalIntegrable ksRho volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 integrableOn_ksRho
  unfold piHat4
  refine intervalIntegral.continuousWithinAt_of_dominated_interval
    (bound := fun δ => (u₀ + 1) / 2 * |ksRho δ|) ?_ ?_ (hiρ.abs.const_mul _) ?_
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact (intervalIntegrable_iff.1 (intervalIntegrable_piHat4_integrand hu)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_one u₀))] with u hu hu1
    rw [uIoc_of_le zero_le_one, ← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_mem_Ioo_Ioc] with δ hδ
    obtain ⟨w0, w1⟩ := piHat4_weight_mem hu hδ.1.le hδ.2
    have hu1 : u < u₀ + 1 := hu1
    rw [show 2 * δ / (1 - δ ^ 2) * ksRho δ * (u / (u + 4 / (1 - δ ^ 2))) =
      2 * δ / (1 - δ ^ 2) * (u / (u + 4 / (1 - δ ^ 2))) * ksRho δ by ring, norm_mul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg w0]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  · rw [uIoc_of_le zero_le_one, ← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_mem_Ioo_Ioc] with δ hδ
    have hq : 0 < 1 - δ ^ 2 := by nlinarith [hδ.1, hδ.2]
    refine (continuousAt_const.mul (continuousAt_id.div (by fun_prop) ?_)).continuousWithinAt
    have : 0 < 4 / (1 - δ ^ 2) := by positivity
    change u₀ + 4 / (1 - δ ^ 2) ≠ 0
    linarith

end QED.TotalProof.VPNum

end
