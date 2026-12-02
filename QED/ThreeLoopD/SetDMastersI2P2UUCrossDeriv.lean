/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.ParamHPL
public import QED.Polylog.Basic
import QED.Polylog.LiCalculus
import QED.Polylog.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Differentiating the auxiliary convolution integral of the squared log-𝒰 moment

A linear change to a fixed unit interval turns the integral containing
`Li₂(p/t) - Li₂(p)` into a parameter integral. After differentiation, the
difference quotient of logarithms is uniformly bounded near the upper
limit, and the lower limit is controlled by one logarithm.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory QED.Polylog

namespace QED.ThreeLoopD

/-- The linear map from the unit interval to the interval with endpoints p and 1. -/
noncomputable def i2P2UUCrossT (v p : ℝ) : ℝ := p + (1 - p) * v

/-- The derivative of the transformed difference quotient in the parameter p. -/
noncomputable def i2P2UUCrossDeriv (v p : ℝ) : ℝ :=
  (log (i2P2UUCrossT v p) - log v) / (p * (1 - v)) +
    log ((1 - p) * v / i2P2UUCrossT v p) / i2P2UUCrossT v p

private noncomputable def i2P2UUCrossIntegrand (v p : ℝ) : ℝ :=
  (Li₂ (p / i2P2UUCrossT v p) - Li₂ p) / (1 - v)

/-- Auxiliary integral for the convolution of the two reflected logarithms. -/
noncomputable def i2P2UUCrossAux (p : ℝ) : ℝ :=
  ∫ v in Ioo (0 : ℝ) 1, (Li₂ (p / i2P2UUCrossT v p) - Li₂ p) / (1 - v)

private theorem i2P2UUCrossT_bounds {v p : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1)
    (hp : p ∈ Ioo (0 : ℝ) 1) :
    p < i2P2UUCrossT v p ∧ v < i2P2UUCrossT v p ∧ i2P2UUCrossT v p < 1 := by
  unfold i2P2UUCrossT
  exact ⟨by linarith [mul_pos (sub_pos.mpr hp.2) hv.1],
    by linarith [mul_pos hp.1 (sub_pos.mpr hv.2)],
    by linarith [mul_pos (sub_pos.mpr hp.2) (sub_pos.mpr hv.2)]⟩

private theorem i2P2UUCrossIntegrand_deriv {v p : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1)
    (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (i2P2UUCrossIntegrand v) (i2P2UUCrossDeriv v p) p := by
  obtain ⟨hTp, _, hT1⟩ := i2P2UUCrossT_bounds hv hp
  set T := i2P2UUCrossT v p
  have hT : 0 < T := hp.1.trans hTp
  have ht : HasDerivAt (i2P2UUCrossT v) (1 - v) p := by
    have h := ((hasDerivAt_id' p).mul_const (1 - v)).add_const v
    refine (h.congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => ?_)
    unfold i2P2UUCrossT
    ring
  have hR : HasDerivAt (fun y => y / i2P2UUCrossT v y) (v / T ^ 2) p := by
    refine ((hasDerivAt_id' p).div ht hT.ne').congr_deriv ?_
    have e : T - p * (1 - v) = v := by unfold T i2P2UUCrossT; ring
    change (1 * T - p * (1 - v)) / T ^ 2 = v / T ^ 2
    rw [one_mul, e]
  have hr0 : 0 < p / T := div_pos hp.1 hT
  have hr1 : p / T < 1 := (div_lt_one hT).2 hTp
  have hLi := hasDerivAt_Li_two_comp hR (by rwa [abs_of_pos hr0]) hr0.ne'
  have hLi' := hasDerivAt_Li₂ (by rw [abs_of_pos hp.1]; exact hp.2) hp.1.ne'
  unfold i2P2UUCrossIntegrand
  refine ((hLi.sub hLi').div_const (1 - v)).congr_deriv ?_
  have e : 1 - p / T = (1 - p) * v / T := by
    field_simp [hT.ne']
    unfold T i2P2UUCrossT
    ring
  change (-log (1 - p / T) * (v / T ^ 2 / (p / T)) - (-log (1 - p) / p)) / (1 - v) = _
  rw [e]
  change _ = (log T - log v) / (p * (1 - v)) + log ((1 - p) * v / T) / T
  have h1p := sub_pos.mpr hp.2
  rw [log_div (mul_pos h1p hv.1).ne' hT.ne', log_mul h1p.ne' hv.1.ne']
  field_simp [hT.ne', hp.1.ne', (sub_pos.mpr hv.2).ne']
  unfold T i2P2UUCrossT
  ring

private theorem i2P2UUCrossIntegrand_meas {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    AEStronglyMeasurable (fun v => i2P2UUCrossIntegrand v p)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hmap : MapsTo (fun v => p / i2P2UUCrossT v p) (Ioo (0 : ℝ) 1) (Icc (-1) 1) := by
    intro v hv
    have hTp := (i2P2UUCrossT_bounds hv hp).1
    have hT := hp.1.trans hTp
    exact ⟨by linarith [div_pos hp.1 hT], ((div_lt_one hT).2 hTp).le⟩
  have ht : ContinuousOn (fun v => p / i2P2UUCrossT v p) (Ioo (0 : ℝ) 1) :=
    continuousOn_const.div (by unfold i2P2UUCrossT; fun_prop)
      (fun v hv => (hp.1.trans (i2P2UUCrossT_bounds hv hp).1).ne')
  unfold i2P2UUCrossIntegrand
  exact ((continuousOn_Li₂.comp ht hmap).sub continuousOn_const |>.div (by fun_prop)
    (fun v hv => (sub_pos.mpr hv.2).ne')).aestronglyMeasurable measurableSet_Ioo

private theorem i2P2UUCrossIntegrand_bound {p v : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioo (0 : ℝ) 1) :
    |i2P2UUCrossIntegrand v p| ≤ 2 * (π ^ 2 / 3) + -log (1 - 2 * p / (1 + p)) / p := by
  let r := 2 * p / (1 + p)
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have hpr : p ≤ r := by
    unfold r
    rw [le_div_iff₀ (by linarith [hp.1])]
    nlinarith [mul_nonneg hp.1.le h1p.le]
  have hr : r < 1 := by
    unfold r
    rw [div_lt_one (by linarith [hp.1])]
    linarith [hp.2]
  let C := -log (1 - r) / p
  have hC : 0 ≤ C := by
    unfold C
    exact div_nonneg (neg_nonneg.mpr (log_nonpos (sub_pos.mpr hr).le
      (sub_le_self 1 (hp.1.le.trans hpr)))) hp.1.le
  let K := 2 * (π ^ 2 / 3) + C
  obtain ⟨hTp, _, hT1⟩ := i2P2UUCrossT_bounds hv hp
  set T := i2P2UUCrossT v p
  have hT := hp.1.trans hTp
  have hq : p / T ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hp.1 hT, (div_lt_one hT).2 hTp⟩
  have hv1 : 0 < 1 - v := sub_pos.mpr hv.2
  rw [i2P2UUCrossIntegrand, abs_div, abs_of_pos hv1]
  change |Li₂ (p / T) - Li₂ p| / (1 - v) ≤ K
  by_cases hv' : v ≤ 1 / 2
  · have hqL := abs_Li_le (k := 2) (y := p / T) le_rfl (by rw [abs_of_pos hq.1]; exact hq.2.le)
    have hpL := abs_Li_le (k := 2) (y := p) le_rfl (by rw [abs_of_pos hp.1]; exact hp.2.le)
    rw [abs_of_pos hq.1] at hqL
    rw [abs_of_pos hp.1, Li_two] at hpL
    rw [Li_two] at hqL
    have hB : |Li₂ (p / T) - Li₂ p| ≤ π ^ 2 / 3 := by
      have hqh := mul_le_mul_of_nonneg_left hq.2.le (show 0 ≤ π ^ 2 / 6 by positivity)
      have hph := mul_le_mul_of_nonneg_left hp.2.le (show 0 ≤ π ^ 2 / 6 by positivity)
      have ht := abs_add_le (Li₂ (p / T)) (-Li₂ p)
      rw [← sub_eq_add_neg, abs_neg] at ht
      linarith
    have hb : (π ^ 2 / 3) / (1 - v) ≤ 2 * (π ^ 2 / 3) := by
      rw [div_le_iff₀ hv1]
      nlinarith [mul_nonneg (sq_nonneg π) (show 0 ≤ 1 - 2 * v by linarith)]
    exact (div_le_div_of_nonneg_right hB hv1.le).trans (hb.trans (le_add_of_nonneg_right hC))
  · have hqr : p / T ≤ r := by
      unfold r
      rw [div_le_div_iff₀ hT (by linarith [hp.1])]
      unfold T i2P2UUCrossT
      nlinarith [mul_nonneg hp.1.le (mul_nonneg h1p.le (show 0 ≤ 2 * v - 1 by linarith))]
    have hpq : p ≤ p / T := by
      rw [le_div_iff₀ hT]
      exact mul_le_of_le_one_right hp.1.le hT1.le
    have hc : |Li₂ (p / T) - Li₂ p| ≤ C * |p / T - p| := by
      have hD (x : ℝ) (hx : x ∈ Icc p r) :
          HasDerivWithinAt Li₂ (-log (1 - x) / x) (Icc p r) x := by
        have hx0 := hp.1.trans_le hx.1
        have habs : |x| < 1 := by rw [abs_of_pos hx0]; exact hx.2.trans_lt hr
        exact (hasDerivAt_Li₂ habs hx0.ne').hasDerivWithinAt
      have hB (x : ℝ) (hx : x ∈ Icc p r) : ‖-log (1 - x) / x‖ ≤ C := by
        have hx0 := hp.1.trans_le hx.1
        have hx1 := hx.2.trans_lt hr
        have hn := neg_nonneg.mpr (log_nonpos (sub_pos.mpr hx1).le (sub_le_self 1 hx0.le))
        rw [Real.norm_of_nonneg (div_nonneg hn hx0.le)]
        refine div_le_div_of_nonneg_left hn hp.1 hx.1 |>.trans ?_
        apply div_le_div_of_nonneg_right _ hp.1.le
        exact neg_le_neg (log_le_log (sub_pos.mpr hr) (sub_le_sub_left hx.2 1))
      simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        hD hB (convex_Icc p r) ⟨le_rfl, hpr⟩ ⟨hpq, hqr⟩
    have hh : |p / T - p| ≤ 1 - v := by
      rw [abs_of_nonneg (sub_nonneg.mpr hpq)]
      have e : p / T - p = (p / T) * (1 - p) * (1 - v) := by
        field_simp [hT.ne']
        unfold T i2P2UUCrossT
        ring
      rw [e]
      refine mul_le_of_le_one_left hv1.le ?_
      exact (mul_le_of_le_one_right hq.1.le (show 1 - p ≤ 1 by linarith [hp.1])).trans hq.2.le
    rw [div_le_iff₀ hv1]
    exact (hc.trans (mul_le_mul_of_nonneg_left hh hC)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hv1.le)

private theorem i2P2UUCrossIntegrand_integrable {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun v => i2P2UUCrossIntegrand v p) (Ioo (0 : ℝ) 1) := by
  let K := 2 * (π ^ 2 / 3) + -log (1 - 2 * p / (1 + p)) / p
  have hK : IntegrableOn (fun _ : ℝ => K) (Ioo 0 1) :=
    integrableOn_const (hs := by simp [Real.volume_Ioo])
  refine hK.mono' (i2P2UUCrossIntegrand_meas hp)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun v hv => ?_)
  rw [Real.norm_eq_abs]
  exact i2P2UUCrossIntegrand_bound hp hv

private theorem i2P2UUCrossDeriv_bound {p v d : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioo (0 : ℝ) 1) (hd : 0 < d) (hdp : d ≤ p) (hd1 : d ≤ 1 - p) :
    |i2P2UUCrossDeriv v p| ≤ (2 + |log d| + 3 * |log v|) / d := by
  obtain ⟨hTp, hTv, hT1⟩ := i2P2UUCrossT_bounds hv hp
  set T := i2P2UUCrossT v p
  have hT := hp.1.trans hTp
  have h1v := sub_pos.mpr hv.2
  have h1p := sub_pos.mpr hp.2
  have hN : 0 ≤ log T - log v := sub_nonneg.mpr (log_le_log hv.1 hTv.le)
  have hlog : log T - log v ≤ 2 * (1 + |log v|) * (1 - v) := by
    rcases le_or_gt v (1 / 2) with h | h
    · have hLT := log_nonpos hT.le hT1.le
      have hh := abs_nonneg (log v)
      have hd' := neg_le_abs (log v)
      nlinarith [mul_nonneg (show 0 ≤ 1 - 2 * v by linarith) hh]
    · have h' := log_le_sub_one_of_pos (div_pos hT hv.1)
      rw [log_div hT.ne' hv.1.ne'] at h'
      have e : T / v - 1 = p * (1 - v) / v := by
        field_simp [hv.1.ne']
        unfold T i2P2UUCrossT
        ring
      rw [e] at h'
      refine h'.trans ((div_le_iff₀ hv.1).2 ?_)
      have hpv : p ≤ 2 * v := by linarith [hp.2]
      have hpv' : 2 * v ≤ 2 * (1 + |log v|) * v :=
        mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (log v)]) hv.1.le
      nlinarith [mul_le_mul_of_nonneg_right (hpv.trans hpv') h1v.le]
  have hfirst : |(log T - log v) / (p * (1 - v))| ≤ 2 * (1 + |log v|) / d := by
    rw [abs_of_nonneg (div_nonneg hN (mul_pos hp.1 h1v).le)]
    calc
      _ ≤ (2 * (1 + |log v|) * (1 - v)) / (d * (1 - v)) :=
        (div_le_div_of_nonneg_left hN (mul_pos hd h1v)
          (mul_le_mul_of_nonneg_right hdp h1v.le)).trans
          (div_le_div_of_nonneg_right hlog (mul_pos hd h1v).le)
      _ = _ := by field_simp
  have hU : 0 < (1 - p) * v / T := div_pos (mul_pos h1p hv.1) hT
  have hU1 : (1 - p) * v / T ≤ 1 := by
    rw [div_le_one hT]
    unfold T i2P2UUCrossT
    linarith [hp.1]
  have hdv : d * v ≤ (1 - p) * v / T := by
    rw [le_div_iff₀ hT]
    exact (mul_le_of_le_one_right (mul_pos hd hv.1).le hT1.le).trans
      (mul_le_mul_of_nonneg_right hd1 hv.1.le)
  have hsecond : |log ((1 - p) * v / T) / T| ≤ (|log d| + |log v|) / d := by
    rw [abs_div, abs_of_pos hT, abs_of_nonpos (log_nonpos hU.le hU1)]
    have h := log_le_log (mul_pos hd hv.1) hdv
    rw [log_mul hd.ne' hv.1.ne'] at h
    have hu := neg_nonneg.mpr (log_nonpos hU.le hU1)
    refine (div_le_div_of_nonneg_left hu hd (hdp.trans hTp.le)).trans ?_
    exact div_le_div_of_nonneg_right (by linarith [neg_le_abs (log d), neg_le_abs (log v)]) hd.le
  unfold i2P2UUCrossDeriv
  refine (abs_add_le ..).trans ?_
  calc _ ≤ 2 * (1 + |log v|) / d + (|log d| + |log v|) / d := add_le_add hfirst hsecond
       _ = _ := by ring

/-- Differentiation under the fixed-domain convolution integral. -/
theorem hasDerivAt_i2P2UUCrossAux {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt i2P2UUCrossAux (∫ v in Ioo (0 : ℝ) 1, i2P2UUCrossDeriv v p) p := by
  let d := min p (1 - p) / 2
  have hd : 0 < d := div_pos (lt_min hp.1 (sub_pos.mpr hp.2)) (by norm_num)
  let B (v : ℝ) := (2 + |log d| + 3 * |log v|) / d
  have hlog := QED.Polylog.ParamHPL.integrableOn_abs_log_pow_Ioo 1
  simp only [pow_one] at hlog
  have hC : IntegrableOn (fun _ : ℝ => 2 + |log d|) (Ioo 0 1) :=
    integrableOn_const (hs := by simp [Real.volume_Ioo])
  have hB : IntegrableOn B (Ioo 0 1) := (hC.add (hlog.const_mul 3)).div_const d
  have hm : Measurable (fun v => i2P2UUCrossDeriv v p) := by
    unfold i2P2UUCrossDeriv i2P2UUCrossT
    fun_prop
  refine (QED.Polylog.ParamHPL.hasDerivAt_setIntegral_param measurableSet_Ioo hp
    (fun _ => i2P2UUCrossIntegrand_meas) (i2P2UUCrossIntegrand_integrable hp)
    hm.aestronglyMeasurable hd hB ?_ (fun _ hv _ hy => i2P2UUCrossIntegrand_deriv hv hy)).2
  intro v hv y hy hdiff
  obtain ⟨hl, hh⟩ := abs_lt.mp hdiff
  have hdp : d ≤ y := by
    have := min_le_left p (1 - p)
    unfold d at *
    linarith
  have hd1 : d ≤ 1 - y := by
    have := min_le_right p (1 - p)
    unfold d at *
    linarith
  exact i2P2UUCrossDeriv_bound hy hv hd hdp hd1

/-- The auxiliary convolution integral tends to zero as p decreases to zero. -/
theorem tendsto_i2P2UUCrossAux_zero :
    Tendsto i2P2UUCrossAux (𝓝[>] 0) (𝓝 0) := by
  let K := 2 * (π ^ 2 / 3) + 4
  have hK : IntegrableOn (fun _ : ℝ => K) (Ioo 0 1) :=
    integrableOn_const (hs := by simp [Real.volume_Ioo])
  have he : ∀ᶠ p in 𝓝[>] (0 : ℝ), p ∈ Ioo (0 : ℝ) (1 / 2) :=
    Ioo_mem_nhdsGT (by norm_num)
  have hm : ∀ᶠ p in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun v => i2P2UUCrossIntegrand v p) (volume.restrict (Ioo 0 1)) :=
    he.mono fun _ hp => i2P2UUCrossIntegrand_meas ⟨hp.1, hp.2.trans (by norm_num)⟩
  have hb : ∀ᶠ p in 𝓝[>] (0 : ℝ), ∀ v ∈ Ioo (0 : ℝ) 1,
      |i2P2UUCrossIntegrand v p| ≤ K := by
    filter_upwards [he] with p hp v hv
    have hp' : p ∈ Ioo (0 : ℝ) 1 := ⟨hp.1, hp.2.trans (by norm_num)⟩
    refine (i2P2UUCrossIntegrand_bound hp' hv).trans ?_
    have h1p := sub_pos.mpr hp'.2
    have hp1 : 0 < 1 + p := by linarith [hp.1]
    have h : 0 < 1 - 2 * p / (1 + p) := by
      rw [sub_pos, div_lt_one hp1]
      linarith
    have hg := one_sub_inv_le_log_of_pos h
    have e : (1 - 2 * p / (1 + p))⁻¹ - 1 = 2 * p / (1 - p) := by
      have e' : 1 - 2 * p / (1 + p) = (1 - p) / (1 + p) := by field_simp [hp1.ne']; ring
      rw [e', inv_div]
      field_simp [h1p.ne']
      ring
    have ho : -log (1 - 2 * p / (1 + p)) / p ≤ 4 := by
      apply (div_le_iff₀ hp.1).2
      have h' : -log (1 - 2 * p / (1 + p)) ≤ 2 * p / (1 - p) := by rw [← e]; linarith
      refine h'.trans ((div_le_iff₀ h1p).2 ?_)
      nlinarith [mul_nonneg hp.1.le (show 0 ≤ 1 - 2 * p by linarith [hp.2])]
    exact add_le_add_right ho _
  have hpoint : ∀ v ∈ Ioo (0 : ℝ) 1, Tendsto (i2P2UUCrossIntegrand v) (𝓝[>] 0) (𝓝 0) := by
    intro v hv
    have hT : ContinuousAt (i2P2UUCrossT v) 0 := by unfold i2P2UUCrossT; fun_prop
    have hT0 : i2P2UUCrossT v 0 = v := by simp [i2P2UUCrossT]
    have hQ : ContinuousAt (fun p => p / i2P2UUCrossT v p) 0 :=
      continuousAt_id.div hT (by rw [hT0]; exact hv.1.ne')
    have h0 : (0 : ℝ) / i2P2UUCrossT v 0 = 0 := zero_div _
    have hL : ContinuousAt Li₂ 0 := hasDerivAt_Li₂_zero.continuousAt
    have hLc : ContinuousAt Li₂ (0 / i2P2UUCrossT v 0) := by rw [h0]; exact hL
    have hL' : ContinuousAt (fun p => Li₂ (p / i2P2UUCrossT v p)) 0 :=
      ContinuousAt.comp' (f := fun p => p / i2P2UUCrossT v p) hLc hQ
    have hF := (hL'.sub hL).div_const (1 - v)
    have hh := hF.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    unfold i2P2UUCrossIntegrand
    simpa only [Function.comp_apply, Pi.sub_apply, h0, sub_self, zero_div] using hh
  have hlim := QED.Polylog.ParamHPL.tendsto_setIntegral_param measurableSet_Ioo hm hb hK hpoint
  unfold i2P2UUCrossAux
  simpa only [i2P2UUCrossIntegrand, integral_zero] using hlim

/-- The integrand in the auxiliary convolution is integrable on the unit interval. -/
theorem integrableOn_i2P2UUCrossAux {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun v => (Li₂ (p / i2P2UUCrossT v p) - Li₂ p) / (1 - v)) (Ioo 0 1) :=
  i2P2UUCrossIntegrand_integrable hp

end QED.ThreeLoopD
