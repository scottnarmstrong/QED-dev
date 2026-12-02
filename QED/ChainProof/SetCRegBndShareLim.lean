/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCRegBndPhotonLimit
import QED.ChainProof.SetCRegBndShell
import QED.ChainProof.SetCRegDispShellYId
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Fixed spectral mass limits of the centered shares

Subtract the tail at zero before taking the regulator limit. Each difference
is dominated by an integrable logarithm of the distance to the shell endpoint.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory

namespace QED.ChainProof.SetCRegDisp

/-- Limit of the centered shell slope with a single spectral pole. -/
noncomputable def shareSlopeLim (T : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (2 * x * (1 + x) / (shellArg 1 x + T) +
    (1 - x) * Real.log (1 + shellArg 1 x / T))

/-- Limit of the centered shell value with a single spectral pole. -/
noncomputable def shareValLim (T : ℝ) : ℝ :=
  -∫ x in (0 : ℝ)..1, (1 + x) * Real.log (1 + shellArg 1 x / T)

private theorem shellArg_scale (m x : ℝ) : shellArg m x = m ^ 2 * shellArg 1 x := by
  simp only [shellArg, one_pow, one_mul]

private theorem photonTail_scale_shell {m p q T : ℝ} (hm : 0 < m) (hp : 0 < p) (hq : 0 < q)
    (hT : 0 < T) {s : ℝ} (hs : 0 ≤ s) :
    photonTail (vpPhotonT m p q T) (m ^ 2 * s) =
      photonTail (vpPhotonT 1 (p / m) (q / m) T) s := by
  rw [photonTail_eq_Ioi, photonTail_eq_Ioi]
  calc
    _ = m ^ 2 * ∫ v in Ioi s, vpPhotonT m p q T (m ^ 2 * v) := by
      simpa only [smul_eq_mul] using
        (integral_comp_mul_left_Ioi' (vpPhotonT m p q T) s (sq_pos_of_pos hm)).symm
    _ = _ := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun v hv =>
        vpPhotonT_scale hm hp hq hT (hs.trans hv.le)

private theorem intervalIntegrable_share_tail {m p q T : ℝ}
    (hm : 0 < m) (hp : 0 < p) (hq : 0 < q) (hT : 0 < T) :
    IntervalIntegrable (fun x => photonTail (vpPhotonT m p q T) (shellArg m x)) volume 0 1 := by
  apply intervalIntegrable_unit_of_bound ((measurable_photonTail_vp m p q).comp
    (measurable_const.prodMk (measurable_shellArg m))) (photonK p q / (T * m ^ 2) * π)
  intro x hx
  have ha := shellArg_nonneg m (Ioc_subset_Icc_self hx)
  change ‖photonTail (vpPhotonT m p q T) (shellArg m x)‖ ≤ _
  rw [Real.norm_of_nonneg (photonTail_nonneg hp hq hT hm ha)]
  exact photonTail_le hp hq hT hm ha

private theorem tail_log_bound {T x : ℝ} (hT : 1 ≤ T) (hx : x ∈ Ioo (0 : ℝ) 1) :
    Real.log (1 + shellArg 1 x / T) ≤ Real.log 2 - Real.log (1 - x) := by
  have hd := sub_pos.mpr hx.2
  have hx2 := pow_le_one₀ hx.1.le hx.2.le (n := 2)
  have he : shellArg 1 x = x ^ 2 / (1 - x) := by
    simp only [shellArg, QED.TwoLoop.UnitVPLink.photonVar, one_pow, one_mul]
  rw [← Real.log_div (by norm_num) hd.ne']
  apply Real.log_le_log (by rw [he]; positivity)
  rw [he, div_div, add_div', div_le_div_iff₀ (by positivity) hd]
  swap
  · exact (mul_pos hd (zero_lt_one.trans_le hT)).ne'
  rw [show 2 * ((1 - x) * T) = (2 * T) * (1 - x) by ring, mul_le_mul_iff_left₀ hd]
  have hT' : 0 < T := zero_lt_one.trans_le hT
  calc
    1 * ((1 - x) * T) + x ^ 2 ≤ 1 * T + 1 := by
      rw [one_mul, one_mul]
      exact add_le_add (mul_le_of_le_one_left hT'.le (by linarith only [hx.1])) hx2
    _ ≤ 2 * T := by linarith only [hT]

private theorem tendsto_weighted_share_tail {m T : ℝ} (hm : 0 < m) (hT : 1 ≤ T)
    {w : ℝ → ℝ} (hw : Continuous w) (hb : ∀ x ∈ Icc (0 : ℝ) 1, ‖w x‖ ≤ 2) :
    Tendsto (fun p : ℝ × ℝ => ∫ x in (0 : ℝ)..1,
      w x * (photonTail (vpPhotonT m p.1 p.2 T) 0 -
        photonTail (vpPhotonT m p.1 p.2 T) (shellArg m x)))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (∫ x in (0 : ℝ)..1, w x * Real.log (1 + shellArg 1 x / T))) := by
  have ht := zero_lt_one.trans_le hT
  have hlog : IntervalIntegrable (fun x : ℝ => Real.log (1 - x)) volume 0 1 := by
    have h : IntervalIntegrable Real.log volume 0 1 := intervalIntegral.intervalIntegrable_log'
    simpa only [sub_self, sub_zero] using h.symm.comp_sub_left (1 : ℝ)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun x => 2 * (Real.log 2 - Real.log (1 - x)))
    (Eventually.of_forall fun p => ?_) ?_
    ((intervalIntegrable_const.sub hlog).const_mul 2) ?_
  · have htail : Measurable (fun x => photonTail (vpPhotonT m p.1 p.2 T) (shellArg m x)) :=
      (measurable_photonTail_vp m p.1 p.2).comp
        (measurable_const.prodMk (measurable_shellArg m))
    exact (hw.measurable.mul (measurable_const.sub htail)).aestronglyMeasurable
  · filter_upwards [eventually_regRange one_pos 1] with p hp
    filter_upwards [QED.TwoLoop.UnitVPLink.ae_ne_one] with x hx₁ hx
    rw [uIoc_of_le zero_le_one] at hx
    have hx' := Ioc_subset_Icc_self hx
    have hx'' : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, lt_of_le_of_ne hx.2 hx₁⟩
    have hpq := hp.2.1.le.trans hp.2.2.le
    obtain ⟨h0, hle⟩ := photonTail_sub_le_log hm hp.1 hpq ht (shellArg_nonneg m hx')
    have he : shellArg m x / (T * m ^ 2) = shellArg 1 x / T := by
      rw [shellArg_scale]
      field_simp [hm.ne']
    rw [he] at hle
    rw [norm_mul, Real.norm_of_nonneg h0]
    exact mul_le_mul (hb x hx') (hle.trans (tail_log_bound hT hx'')) h0 zero_le_two
  · refine Eventually.of_forall fun x hx => ?_
    rw [uIoc_of_le zero_le_one] at hx
    have hA := shellArg_nonneg 1 (Ioc_subset_Icc_self hx)
    refine ((tendsto_vpPhotonTail_diff_regulators hm ht hA).const_mul (w x)).congr' ?_
    filter_upwards [eventually_regRange one_pos 1] with p hp
    have hq := one_pos.trans hp.2.2
    rw [photonTail_vpPhotonT_scale_zero hm hp.1 hq ht, shellArg_scale m x,
      photonTail_scale_shell hm hp.1 hq ht hA]

private theorem tendsto_share_slope_local {m T : ℝ} (hm : 0 < m) (hT : 0 < T) :
    Tendsto (fun p : ℝ × ℝ => ∫ x in (0 : ℝ)..1,
      2 * m ^ 2 * x * (1 + x) * vpPhotonT m p.1 p.2 T (shellArg m x))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (∫ x in (0 : ℝ)..1, 2 * x * (1 + x) / (shellArg 1 x + T))) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => 4 / T) (Eventually.of_forall fun p => ?_) ?_ intervalIntegrable_const ?_
  · exact (show Measurable fun x : ℝ =>
      2 * m ^ 2 * x * (1 + x) * vpPhotonT m p.1 p.2 T (shellArg m x) from by
      apply Measurable.mul (by fun_prop)
      exact (measurable_vpPhotonT m p.1 p.2).comp
        (measurable_const.prodMk (measurable_shellArg m))).aestronglyMeasurable
  · filter_upwards [eventually_regRange one_pos 1] with p hp
    refine Eventually.of_forall fun x hx => ?_
    rw [uIoc_of_le zero_le_one] at hx
    have ha := shellArg_nonneg 1 (Ioc_subset_Icc_self hx)
    have hq := one_pos.trans hp.2.2
    have hpq := hp.2.1.le.trans hp.2.2.le
    have e : 2 * m ^ 2 * x * (1 + x) * vpPhotonT m p.1 p.2 T (shellArg m x) =
        2 * x * (1 + x) * vpPhotonT 1 (p.1 / m) (p.2 / m) T (shellArg 1 x) := by
      rw [shellArg_scale, ← vpPhotonT_scale hm hp.1 hq hT ha]
      ring
    have hx0 := hx.1.le
    have hr := vpPhotonT_nonneg (div_pos hp.1 hm) (div_pos hq hm) hT one_pos ha
    rw [e, Real.norm_of_nonneg (mul_nonneg (by positivity) hr)]
    have hb := vpPhotonT_le_single one_pos (div_pos hp.1 hm)
      (div_le_div_of_nonneg_right hpq hm.le) hT ha
    rw [one_pow, mul_one] at hb
    have hxw : x * (1 + x) ≤ 1 * 2 :=
      mul_le_mul hx.2 (by linarith only [hx.2]) (by linarith only [hx.1]) zero_le_one
    calc
      _ ≤ 4 * (1 / T) := mul_le_mul (by linarith only [hxw])
        (hb.trans (one_div_le_one_div_of_le hT (le_add_of_nonneg_left ha)))
        (vpPhotonT_nonneg (div_pos hp.1 hm) (div_pos hq hm) hT one_pos ha) (by norm_num)
      _ = _ := by ring
  · filter_upwards [QED.TwoLoop.UnitVPLink.ae_ne_one] with x hx₁ hx
    rw [uIoc_of_le zero_le_one] at hx
    have ha : 0 < shellArg 1 x := by
      simp only [shellArg, QED.TwoLoop.UnitVPLink.photonVar, one_pow, one_mul]
      exact div_pos (sq_pos_of_pos hx.1) (sub_pos.mpr (lt_of_le_of_ne hx.2 hx₁))
    have h := (tendsto_vpPhotonT_regulators hm hT ha tendsto_const_nhds).const_mul
      (2 * x * (1 + x))
    rw [mul_one_div] at h
    refine h.congr' ?_
    filter_upwards [eventually_regRange one_pos 1] with p hp
    rw [shellArg_scale m x, ← vpPhotonT_scale hm hp.1 (one_pos.trans hp.2.2) hT ha.le]
    ring

private theorem intervalIntegrable_share_log {T : ℝ} (hT : 1 ≤ T) :
    IntervalIntegrable (fun x => Real.log (1 + shellArg 1 x / T)) volume 0 1 := by
  have hlog : IntervalIntegrable (fun x : ℝ => Real.log (1 - x)) volume 0 1 := by
    have h : IntervalIntegrable Real.log volume 0 1 := intervalIntegral.intervalIntegrable_log'
    simpa only [sub_self, sub_zero] using h.symm.comp_sub_left (1 : ℝ)
  refine (intervalIntegrable_const (c := Real.log 2) |>.sub hlog).mono_fun'
    ((measurable_const.add ((measurable_shellArg 1).div_const T)).log).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_of_ae QED.TwoLoop.UnitVPLink.ae_ne_one,
    ae_restrict_mem (μ := volume) measurableSet_uIoc] with x hx₁ hx
  rw [uIoc_of_le zero_le_one] at hx
  have ha := shellArg_nonneg 1 (Ioc_subset_Icc_self hx)
  have ht := zero_lt_one.trans_le hT
  rw [Real.norm_of_nonneg (Real.log_nonneg (le_add_of_nonneg_right (div_nonneg ha ht.le)))]
  exact tail_log_bound hT ⟨hx.1, lt_of_le_of_ne hx.2 hx₁⟩

private theorem tendsto_centered_share_combination {m T : ℝ} (hm : 0 < m) (hT : 1 ≤ T)
    (w : ℝ → ℝ) (hw : Continuous w) (hb : ∀ x ∈ Icc (0 : ℝ) 1, ‖w x‖ ≤ 2) :
    Tendsto (fun p : ℝ × ℝ => (∫ x in (0 : ℝ)..1, w x) *
        photonTail (vpPhotonT m p.1 p.2 T) 0 -
      ∫ x in (0 : ℝ)..1, w x * photonTail (vpPhotonT m p.1 p.2 T) (shellArg m x))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (∫ x in (0 : ℝ)..1, w x * Real.log (1 + shellArg 1 x / T))) := by
  refine (tendsto_weighted_share_tail hm hT hw hb).congr' ?_
  filter_upwards [eventually_regRange one_pos 1] with p hp
  have hq := one_pos.trans hp.2.2
  have hi := intervalIntegrable_share_tail hm hp.1 hq (zero_lt_one.trans_le hT)
  simp_rw [mul_sub]
  have hc : IntervalIntegrable (fun x => w x * photonTail (vpPhotonT m p.1 p.2 T) 0)
      volume 0 1 := (hw.mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hc (hi.continuousOn_mul hw.continuousOn),
    intervalIntegral.integral_mul_const]

/-- At fixed spectral mass the centered Feynman shell value has a finite limit. -/
theorem tendsto_seShellVal_centered {m T : ℝ} (hm : 0 < m) (hT : 4 ≤ T) :
    Tendsto (fun p : ℝ × ℝ => seShellVal (vpPhotonT m p.1 p.2 T) m -
        3 / 2 * photonTail (vpPhotonT m p.1 p.2 T) 0) (𝓝[>] 0 ×ˢ atTop) (𝓝 (shareValLim T)) := by
  have hi : IntervalIntegrable (fun x : ℝ => x) volume 0 1 :=
    continuous_id.intervalIntegrable 0 1
  have hw : (∫ x in (0 : ℝ)..1, (1 + x)) = 3 / 2 := by
    rw [intervalIntegral.integral_add intervalIntegrable_const hi,
      intervalIntegral.integral_const, integral_id]
    norm_num
  have h := (tendsto_centered_share_combination hm (by linarith only [hT]) (fun x => 1 + x)
    (by fun_prop) (by
      intro x hx
      rw [Real.norm_of_nonneg (by linarith only [hx.1])]
      linarith only [hx.2])).neg
  simpa only [seShellVal, shareValLim, hw, neg_sub] using h

/-- At fixed spectral mass the centered Feynman shell slope has a finite limit. -/
theorem tendsto_seShellSlope_centered {m T : ℝ} (hm : 0 < m) (hT : 4 ≤ T) :
    Tendsto (fun p : ℝ × ℝ => seShellSlope (vpPhotonT m p.1 p.2 T) m +
        photonTail (vpPhotonT m p.1 p.2 T) 0 / 2) (𝓝[>] 0 ×ˢ atTop) (𝓝 (shareSlopeLim T)) := by
  have h1 : 1 ≤ T := by linarith only [hT]
  have ht := zero_lt_one.trans_le h1
  have hi : IntervalIntegrable (fun x : ℝ => x) volume 0 1 :=
    continuous_id.intervalIntegrable 0 1
  have hw : Continuous (fun x : ℝ => 1 - x) := by fun_prop
  have hwI : (∫ x in (0 : ℝ)..1, (1 - x)) = 1 / 2 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
      intervalIntegral.integral_const, integral_id]
    norm_num
  have h := (tendsto_share_slope_local hm ht).add
    (tendsto_centered_share_combination hm h1 _ hw (by
      intro x hx
      rw [Real.norm_of_nonneg (sub_nonneg.mpr hx.2)]
      linarith only [hx.1]))
  have hI₀ : IntervalIntegrable (fun x : ℝ => 2 * x * (1 + x) / (shellArg 1 x + T))
      volume 0 1 := by
    apply intervalIntegrable_unit_of_bound
      ((show Measurable (fun x : ℝ => 2 * x * (1 + x)) by fun_prop).div
        ((measurable_shellArg 1).add_const T)) (4 / T)
    intro x hx
    have ha := shellArg_nonneg 1 (Ioc_subset_Icc_self hx)
    have hx0 := hx.1.le
    change ‖2 * x * (1 + x) / (shellArg 1 x + T)‖ ≤ 4 / T
    rw [Real.norm_of_nonneg (div_nonneg (by positivity) (add_nonneg ha ht.le))]
    have hxw : x * (1 + x) ≤ 1 * 2 :=
      mul_le_mul hx.2 (by linarith only [hx.2]) (by linarith only [hx.1]) zero_le_one
    exact div_le_div_of_nonneg_right (by linarith only [hxw]) (by positivity) |>.trans
      (div_le_div_of_nonneg_left (by norm_num) ht (le_add_of_nonneg_left ha))
  have hI₁ := (intervalIntegrable_share_log h1).continuousOn_mul hw.continuousOn
  rw [← intervalIntegral.integral_add hI₀ hI₁] at h
  refine h.congr' ?_
  filter_upwards [eventually_regRange one_pos 1] with p hp
  have hq := one_pos.trans hp.2.2
  let R := vpPhotonT m p.1 p.2 T
  have hI : IntervalIntegrable (fun x => 2 * m ^ 2 * x * (1 + x) * R (shellArg m x))
      volume 0 1 := by
    have hR : Measurable (fun x => R (shellArg m x)) :=
      (measurable_vpPhotonT m p.1 p.2).comp
        (measurable_const.prodMk (measurable_shellArg m))
    refine intervalIntegrable_unit_of_bound
      ((show Measurable (fun x : ℝ => 2 * m ^ 2 * x * (1 + x)) by fun_prop).mul hR) (4 / T) ?_
    intro x hx
    have ha := shellArg_nonneg m (Ioc_subset_Icc_self hx)
    have hr := vpPhotonT_nonneg hp.1 hq ht hm ha
    have hr' := (vpPhotonT_le_single hm hp.1 (hp.2.1.le.trans hp.2.2.le) ht ha).trans
      (one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_left ha))
    have hxw : x * (1 + x) ≤ 1 * 2 :=
      mul_le_mul hx.2 (by linarith only [hx.2]) (by linarith only [hx.1]) zero_le_one
    have hx0 := hx.1.le
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hr)]
    refine (mul_le_mul (show 2 * m ^ 2 * x * (1 + x) ≤ 4 * m ^ 2 by
      nlinarith only [mul_le_mul_of_nonneg_left hxw (sq_nonneg m)]) hr' hr
      (by positivity)).trans_eq ?_
    field_simp [hm.ne']
  rw [hwI, seShellSlope, intervalIntegral.integral_sub hI
    ((intervalIntegrable_share_tail hm hp.1 hq ht).continuousOn_mul hw.continuousOn)]
  ring

end QED.ChainProof.SetCRegDisp
