/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.PairingBase

/-!
# Group I(c): the regulated inner photon

`pairing_statement` proves `PairingStatement`: the pairing of a density with the regulated inner
photon is bounded by `(4 / β) K T ^ (-β)`, uniformly in the photon regulators, and tends to the
integral of the density over `(T, ∞)` when these are removed.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace QED.FourLoop.DressedLoop

noncomputable section

variable {F f : ℝ → ℝ} {a b β K T : ℝ}

/-- The uniform bound of the pairing. It holds for all positive photon regulators. -/
theorem innerPairing_le (hK : 0 ≤ K) (hf : ∀ u, 0 < u → |f u| ≤ K * u ^ (-2 - β)) (hβ : 0 < β)
    (hβ1 : β ≤ 1) (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) :
    |innerPairing f a b T| ≤ 4 / β * K * T ^ (-β) := by
  have h1 := knots_le hK hf hβ hβ1 hb hb hT
  have h2 := knots_le hK hf hβ hβ1 ha hb hT
  have h3 := knots_le hK hf hβ hβ1 ha ha hT
  have e : 4 / β * K * T ^ (-β) = 4 * (K / β * T ^ (-β)) := by ring
  rw [innerPairing, abs_neg, e]
  have t := abs_add_le (b ^ 2 * knots f b b T - 2 * a * b * knots f a b T) (a ^ 2 * knots f a a T)
  have t' := abs_sub (b ^ 2 * knots f b b T) (2 * a * b * knots f a b T)
  have e1 : |b ^ 2 * knots f b b T| = b * b * |knots f b b T| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg b), sq]
  have e2 : |2 * a * b * knots f a b T| = 2 * (a * b * |knots f a b T|) := by
    rw [abs_mul, abs_of_pos (by positivity)]; ring
  have e3 : |a ^ 2 * knots f a a T| = a * a * |knots f a a T| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg a), sq]
  linarith

theorem power_integrable (hβ : 0 < β) (hT : 0 < T) (c : ℝ) :
    IntegrableOn (fun u : ℝ => c * u ^ (-1 - β)) (Ioi T) :=
  (integrableOn_Ioi_rpow_of_lt (by linarith) hT).const_mul c

theorem power_integral (hβ : 0 < β) (hT : 0 < T) (c : ℝ) :
    ∫ u in Ioi T, c * u ^ (-1 - β) = c / β * T ^ (-β) := by
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hT,
    show -1 - β + 1 = -β by ring]
  field_simp

/-- A function that vanishes at infinity is bounded by the integral of the bound of its slope. -/
theorem tail_le (hF : ∀ u, 0 < u → HasDerivAt F (f u) u) (h0 : Tendsto F atTop (𝓝 0))
    (hc : ContinuousOn f (Ioi 0)) (hK : 0 ≤ K) (hf : ∀ u, 0 < u → |f u| ≤ K * u ^ (-2 - β))
    (hβ : 0 < β) {u : ℝ} (hu : 0 < u) : |F u| ≤ K * u ^ (-1 - β) := by
  have hb := power_integrable (β := 1 + β) (by linarith) hu K
  have e : -1 - (1 + β) = -2 - β := by ring
  rw [e] at hb
  have hle : ∀ᵐ t ∂volume.restrict (Ioi u), ‖f t‖ ≤ K * t ^ (-2 - β) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hf t (hu.trans ht)
  have hi : IntegrableOn f (Ioi u) := hb.mono'
    ((hc.mono (Ioi_subset_Ioi hu.le)).aestronglyMeasurable measurableSet_Ioi) hle
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t (ht : u ≤ t) => hF t (hu.trans_le ht))
    hi h0
  have hn := norm_integral_le_of_norm_le hb hle
  rw [h, zero_sub, norm_neg, Real.norm_eq_abs, ← e, power_integral (by linarith) hu] at hn
  refine hn.trans ?_
  rw [show -(1 + β) = -1 - β by ring]
  exact mul_le_mul_of_nonneg_right (div_le_self hK (by linarith)) (by positivity)

/-- `knots` with two equal squared masses, after an integration by parts. -/
theorem knots_double (hF : ∀ u, 0 < u → HasDerivAt F (f u) u) (hc : ContinuousOn f (Ioi 0))
    (hT : 0 < T) (hb : T < b) :
    knots f b b T = F b / (b - T) - (∫ u in T..b, F u) / (b - T) ^ 2 := by
  have hb0 := hT.trans hb
  have hd : b - T ≠ 0 := (sub_pos.mpr hb).ne'
  have hpos {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : 0 < (b - T) * r + T := by
    have := segment_pos hb0 hT hr
    linarith
  have h1 : knots f b b T = ∫ r in (0 : ℝ)..1, r * f ((b - T) * r + T) := by
    have e (p : ℝ × ℝ) : p.1 * f ((b * p.2 + b * (1 - p.2)) * p.1 + T * (1 - p.1)) =
        p.1 * f ((b - T) * p.1 + T) * (1 : ℝ) := by
      rw [mul_one]; congr 2; ring
    rw [knots_eq]
    simp only [e]
    rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun r => r * f ((b - T) * r + T))
      (fun _ => (1 : ℝ)), intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    simp
  have hv (r : ℝ) (hr : r ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun r => F ((b - T) * r + T) / (b - T)) (f ((b - T) * r + T)) r := by
    rw [uIcc_of_le zero_le_one] at hr
    have hl : HasDerivAt (fun r : ℝ => (b - T) * r + T) (b - T) r := by
      simpa using ((hasDerivAt_id r).const_mul (b - T)).add_const T
    have := ((hF _ (hpos hr)).comp r hl).div_const (b - T)
    rwa [mul_div_cancel_right₀ _ hd] at this
  have hfc : ContinuousOn (fun r => f ((b - T) * r + T)) (Icc 0 1) :=
    hc.comp (by fun_prop) fun r hr => hpos hr
  rw [h1, intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := fun r => r) (u' := fun _ => 1)
    (fun r _ => hasDerivAt_id r) hv intervalIntegrable_const
    (hfc.intervalIntegrable_of_Icc zero_le_one)]
  simp only [one_mul, mul_one, zero_mul, sub_zero, sub_add_cancel]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_mul_add F hd T]
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul]
  field_simp

/-- The part of the pairing with the heavy photon regulator only. -/
theorem heavy_lim (hF : ∀ u, 0 < u → HasDerivAt F (f u) u) (h0 : Tendsto F atTop (𝓝 0))
    (hc : ContinuousOn f (Ioi 0)) (hK : 0 ≤ K) (hf : ∀ u, 0 < u → |f u| ≤ K * u ^ (-2 - β))
    (hβ : 0 < β) (hT : 0 < T) :
    Tendsto (fun b => b ^ 2 * knots f b b T) atTop (𝓝 (-∫ u in Ioi T, F u)) := by
  have hFc : ContinuousOn F (Ioi 0) := fun u hu => (hF u hu).continuousAt.continuousWithinAt
  have hi : IntegrableOn F (Ioi T) := (power_integrable hβ hT K).mono'
    ((hFc.mono (Ioi_subset_Ioi hT.le)).aestronglyMeasurable measurableSet_Ioi) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        using tail_le hF h0 hc hK hf hβ (hT.trans hu))
  have h1 := intervalIntegral_tendsto_integral_Ioi T hi tendsto_id
  have hr : Tendsto (fun b : ℝ => b / (b - T)) atTop (𝓝 1) := by
    have h : Tendsto (fun b : ℝ => 1 + T / (b - T)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ (-T) tendsto_id))
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop T] with b hb
    have : b - T ≠ 0 := (sub_pos.mpr hb).ne'
    field_simp
    ring
  have h2 : Tendsto (fun b => b * F b) atTop (𝓝 0) := by
    have hz : Tendsto (fun b : ℝ => K * b ^ (-β)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hβ).const_mul K
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [eventually_gt_atTop 0] with b hb
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hb]
    refine (mul_le_mul_of_nonneg_left (tail_le hF h0 hc hK hf hβ hb) hb.le).trans_eq ?_
    rw [show -1 - β = -1 + -β by ring, Real.rpow_add hb, Real.rpow_neg_one]
    field_simp
  have h := (hr.mul h2).sub ((hr.pow 2).mul h1)
  simp only [mul_zero, one_pow, one_mul, zero_sub] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop T] with b hb
  rw [knots_double hF hc hT hb]
  simp only [id]
  generalize b - T = d
  ring

/-- **The estimate and the limit of the regulated inner photon.** -/
theorem pairing_statement : PairingStatement := by
  intro β hβ hβ1
  refine ⟨4 / β, by positivity, fun F f K hK hF h0 hc hf T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  refine ⟨fun a b ha _ hb => innerPairing_le hK hf hβ hβ1.le ha (one_pos.trans_le hb) hT0, ?_⟩
  have hz : Tendsto (fun p : ℝ × ℝ => K / (β ^ 2 * T) * p.1 ^ (1 - β)) (𝓝[>] 0 ×ˢ atTop)
      (𝓝 0) := by
    have h : Tendsto (fun a : ℝ => a ^ (1 - β)) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 (1 - β) (Or.inr (by linarith))).tendsto
      rw [Real.zero_rpow (by linarith)] at this
      exact this.mono_left nhdsWithin_le_nhds
    simpa using (h.comp tendsto_fst).const_mul (K / (β ^ 2 * T))
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop, 0 < p.1 ∧ 0 < p.2 :=
    (eventually_mem_nhdsWithin.prod_mk (eventually_gt_atTop (0 : ℝ)))
  have hab : Tendsto (fun p : ℝ × ℝ => p.1 * p.2 * knots f p.1 p.2 T) (𝓝[>] 0 ×ˢ atTop)
      (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [hev] with p hp
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (mul_pos hp.1 hp.2)]
    exact knots_le_small hK hf hβ hβ1.le hp.1 hp.2 hT0
  have haa : Tendsto (fun p : ℝ × ℝ => p.1 * p.1 * knots f p.1 p.1 T) (𝓝[>] 0 ×ˢ atTop)
      (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [hev] with p hp
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (mul_pos hp.1 hp.1)]
    exact knots_le_small hK hf hβ hβ1.le hp.1 hp.1 hT0
  have hbb := (heavy_lim hF h0 hc hK hf hβ hT0).comp (tendsto_snd (f := 𝓝[>] (0 : ℝ)))
  have h := ((hbb.sub (hab.const_mul 2)).add haa).neg
  simp only [mul_zero, sub_zero, add_zero, neg_neg] at h
  refine h.congr fun p => ?_
  simp only [innerPairing, Function.comp]
  ring

end

end QED.FourLoop.DressedLoop

end
