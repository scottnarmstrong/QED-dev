/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import QED.DimReg.BetaPrime
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The complex Beta integral used for the radial variable in Wick rotation. -/

public section

open Complex MeasureTheory Set
open scoped Real Topology

namespace QED.Integration.LoopWick

private theorem integral_beta_of_pos_shift {a c : ℝ} {s : ℂ}
    (ha : 0 < a) (has : a < s.re) (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((a : ℂ) - 1) * ((t : ℂ) + c) ^ (-s) =
      (c : ℂ) ^ ((a : ℂ) - s) * (Gamma a * Gamma (s - a) / Gamma s) := by
  have ha' : 0 < (a : ℂ).re := by simpa
  have hb : 0 < (s - (a : ℂ)).re := by simpa using sub_pos.mpr has
  have hsum : (a : ℂ) + (s - a) = s := by ring
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  calc
    _ = ∫ t in Ioi (0 : ℝ), (c : ℂ) ^ (-s) *
          QED.DimReg.betaPrimeIntegrand a (s - a) c⁻¹ t := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        have ht' : 0 < t := ht
        have hprod : t + c = c * (1 + c⁻¹ * t) := by
          field_simp
          ring
        dsimp only
        conv_lhs => rw [← ofReal_add, hprod, ofReal_mul,
          mul_cpow_ofReal_nonneg hc.le (by positivity)]
        rw [QED.DimReg.betaPrimeIntegrand, hsum]
        ring
    _ = _ := by
      rw [integral_const_mul, QED.DimReg.integral_betaPrime ha' hb (inv_pos.mpr hc),
        hsum, QED.DimReg.ofReal_inv_cpow hc, neg_neg, ← mul_assoc, ← cpow_add _ _ hc']
      congr 2
      ring

private theorem beta_shift_lower_bound {w : ℂ} (hw : w ∈ slitPlane) :
    ∃ r k : ℝ, 0 < r ∧ 0 < k ∧
      ∀ z ∈ Metric.ball w r, ∀ t : ℝ, 0 ≤ t → k * (1 + t) ≤ ‖(t : ℂ) + z‖ := by
  obtain ⟨b, hb, hbase⟩ : ∃ b : ℝ, 0 < b ∧ ∀ t : ℝ, 0 ≤ t → b ≤ ‖(t : ℂ) + w‖ := by
    rcases mem_slitPlane_iff.mp hw with hr | hi
    · refine ⟨w.re, hr, fun t ht => ?_⟩
      have h := (le_abs_self (((t : ℂ) + w).re)).trans (abs_re_le_norm _)
      simp only [add_re, ofReal_re] at h
      linarith
    · refine ⟨|w.im|, abs_pos.mpr hi, fun t _ => ?_⟩
      simpa only [add_im, ofReal_im, zero_add] using abs_im_le_norm ((t : ℂ) + w)
  let r := min (b / 2) 1
  let k := (1 + (2 + ‖w‖) / (b / 2))⁻¹
  have hr : 0 < r := lt_min (by positivity) zero_lt_one
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨r, k, hr, hk, ?_⟩
  intro z hz t ht
  have hdist : ‖z - w‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have htri : ‖(t : ℂ) + w‖ ≤ ‖(t : ℂ) + z‖ + ‖z - w‖ := by
    simpa only [show (t : ℂ) + z + (w - z) = (t : ℂ) + w by abel, norm_sub_rev] using
      norm_add_le ((t : ℂ) + z) (w - z)
  have hlo : b / 2 ≤ ‖(t : ℂ) + z‖ := by
    have := hbase t ht
    have : r ≤ b / 2 := min_le_left _ _
    linarith
  have hz' : ‖z‖ ≤ ‖w‖ + 1 := by
    have h := norm_add_le w (z - w)
    rw [add_sub_cancel] at h
    have : r ≤ 1 := min_le_right _ _
    linarith
  have ht' : t ≤ ‖(t : ℂ) + z‖ + ‖z‖ := by
    simpa [norm_real, Real.norm_eq_abs, abs_of_nonneg ht] using norm_sub_le ((t : ℂ) + z) z
  have hratio : 1 ≤ ‖(t : ℂ) + z‖ / (b / 2) := (one_le_div (by positivity)).2 hlo
  have hmul := mul_le_mul_of_nonneg_left hratio (show 0 ≤ 2 + ‖w‖ by positivity)
  have htop : 1 + t ≤ ‖(t : ℂ) + z‖ * (1 + (2 + ‖w‖) / (b / 2)) := by
    rw [mul_add, mul_one]
    rw [show ‖(t : ℂ) + z‖ * ((2 + ‖w‖) / (b / 2)) =
      (2 + ‖w‖) * (‖(t : ℂ) + z‖ / (b / 2)) by ring]
    linarith
  rw [show k * (1 + t) = (1 + t) / (1 + (2 + ‖w‖) / (b / 2)) by
    simp [k, div_eq_mul_inv, mul_comm]]
  exact (div_le_iff₀ (by positivity)).2 htop

private theorem beta_norm_le {a t k : ℝ} {s z : ℂ}
    (ht : 0 < t) (hk : 0 < k) (hs : 0 ≤ s.re) (h : k * (1 + t) ≤ ‖(t : ℂ) + z‖) :
    ‖(t : ℂ) ^ ((a : ℂ) - 1) * ((t : ℂ) + z) ^ (-s)‖ ≤
      (k ^ (-s.re) * Real.exp (π * |s.im|)) * (t ^ (a - 1) * (1 + t) ^ (-s.re)) := by
  have hp : 0 < k * (1 + t) := by positivity
  have hz : (t : ℂ) + z ≠ 0 := norm_pos_iff.mp (hp.trans_le h)
  have he : (((t : ℂ) + z).arg * s.im) ≤ π * |s.im| := by
    calc
      _ ≤ |((t : ℂ) + z).arg * s.im| := le_abs_self _
      _ ≤ _ := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_arg_le_pi _) (abs_nonneg _)
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, norm_cpow_of_ne_zero hz,
    sub_re, ofReal_re, one_re, neg_re, neg_im, mul_neg, Real.exp_neg, div_inv_eq_mul]
  have hr := Real.rpow_le_rpow_of_nonpos hp h (neg_nonpos.mpr hs)
  rw [Real.mul_rpow hk.le (by positivity)] at hr
  calc
    _ ≤ t ^ (a - 1) * ((k ^ (-s.re) * (1 + t) ^ (-s.re)) * Real.exp (π * |s.im|)) := by
      gcongr
    _ = _ := by ring

private theorem integrableOn_beta_bound {a p : ℝ} (ha : 0 < a) (hap : a < p) :
    IntegrableOn (fun t : ℝ => t ^ (a - 1) * (1 + t) ^ (-p)) (Ioi 0) := by
  have ha' : 0 < (a : ℂ).re := by simpa
  have hb' : 0 < ((p - a : ℝ) : ℂ).re := by simpa using sub_pos.mpr hap
  have h : IntegrableOn (fun t => ‖QED.DimReg.betaPrimeIntegrand a (↑(p - a : ℝ)) 1 t‖)
      (Ioi 0) := (QED.DimReg.integrableOn_betaPrime ha' hb' zero_lt_one).norm
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  have ht' : 0 < t := ht
  change ‖QED.DimReg.betaPrimeIntegrand a (↑(p - a : ℝ)) 1 t‖ = _
  rw [QED.DimReg.betaPrimeIntegrand, one_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos ht',
    norm_cpow_eq_rpow_re_of_pos (show 0 < 1 + t by positivity)]
  simp

private theorem add_mem_slitPlane_of_nonneg {z : ℂ} (hz : z ∈ slitPlane) {t : ℝ} (ht : 0 ≤ t) :
    (t : ℂ) + z ∈ slitPlane := by
  rw [mem_slitPlane_iff, add_re, add_im, ofReal_re, ofReal_im, zero_add]
  exact (mem_slitPlane_iff.mp hz).imp (fun h => by linarith) id

private theorem beta_integrand_measurable (a : ℝ) (s : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    AEStronglyMeasurable
      (fun t : ℝ => (t : ℂ) ^ ((a : ℂ) - 1) * ((t : ℂ) + z) ^ (-s))
      (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
  have ht' : 0 < t := ht
  have hshift : ContinuousAt (fun x : ℝ => (x : ℂ) + z) t :=
    continuous_ofReal.continuousAt.add continuousAt_const
  have hleft := (continuousAt_cpow_const (b := (a : ℂ) - 1)
    (ofReal_mem_slitPlane.mpr ht')).comp continuous_ofReal.continuousAt
  have hright := (continuousAt_cpow_const (b := -s)
    (add_mem_slitPlane_of_nonneg hz ht'.le)).comp (f := fun x : ℝ => (x : ℂ) + z) hshift
  exact (hleft.mul hright).continuousWithinAt

/-- The shifted complex Beta integrand is absolutely integrable on the positive ray. -/
theorem integrableOn_rpow_mul_add_cpow_loopWick {a : ℝ} {s : ℂ} (ha : 0 < a) (has : a < s.re)
    {w : ℂ} (hw : w ∈ slitPlane) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((a : ℂ) - 1) * ((t : ℂ) + w) ^ (-s))
      (Ioi 0) := by
  obtain ⟨r, k, hr, hk, h⟩ := beta_shift_lower_bound hw
  refine ((integrableOn_beta_bound ha has).const_mul
    (k ^ (-s.re) * Real.exp (π * |s.im|))).mono' (beta_integrand_measurable a s hw) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_)
  have ht' : 0 < t := ht
  exact beta_norm_le ht' hk (ha.trans has).le (h w (Metric.mem_ball_self hr) t ht'.le)

private theorem differentiableOn_beta_shift {a : ℝ} {s : ℂ} (ha : 0 < a) (has : a < s.re) :
    DifferentiableOn ℂ (fun w : ℂ =>
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((a : ℂ) - 1) * ((t : ℂ) + w) ^ (-s)) slitPlane := by
  intro w hw
  obtain ⟨r, k, hr, hk, h⟩ := beta_shift_lower_bound hw
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (isOpen_slitPlane.mem_nhds hw)
  let U := Metric.ball w (min r δ)
  have hU : U ∈ 𝓝 w := Metric.ball_mem_nhds _ (lt_min hr hδ)
  have hslit : U ⊆ slitPlane := (Metric.ball_subset_ball (min_le_right _ _)).trans hsub
  have hradius : U ⊆ Metric.ball w r := Metric.ball_subset_ball (min_le_left _ _)
  let F (z : ℂ) (t : ℝ) := (t : ℂ) ^ ((a : ℂ) - 1) * ((t : ℂ) + z) ^ (-s)
  let D (z : ℂ) (t : ℝ) := -s *
    ((t : ℂ) ^ ((a : ℂ) - 1) * ((t : ℂ) + z) ^ (-(s + 1)))
  have hp : a < (s + 1).re := by simp only [add_re, one_re]; linarith
  let K := ‖-s‖ * (k ^ (-(s + 1).re) * Real.exp (π * |(s + 1).im|))
  have hD : IntegrableOn (fun t : ℝ => K * (t ^ (a - 1) * (1 + t) ^ (-(s + 1).re)))
      (Ioi 0) := (integrableOn_beta_bound ha hp).const_mul K
  have hm : ∀ᶠ z in 𝓝 w, AEStronglyMeasurable (F z) (volume.restrict (Ioi 0)) :=
    Filter.mem_of_superset hU fun z hz => beta_integrand_measurable a s (hslit hz)
  have hi : Integrable (F w) (volume.restrict (Ioi 0)) :=
    integrableOn_rpow_mul_add_cpow_loopWick ha has hw
  have hd : AEStronglyMeasurable (D w) (volume.restrict (Ioi 0)) :=
    (beta_integrand_measurable a (s + 1) hw).const_mul _
  have hb : ∀ᵐ t ∂volume.restrict (Ioi 0 : Set ℝ), ∀ z ∈ U,
      ‖D z t‖ ≤ K * (t ^ (a - 1) * (1 + t) ^ (-(s + 1).re)) := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun t ht z hz => ?_)
    have ht' : 0 < t := ht
    dsimp only [D, K]
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (beta_norm_le ht' hk (ha.trans hp).le (h z (hradius hz) t ht'.le)) (norm_nonneg _)
  have hderiv : ∀ᵐ t ∂volume.restrict (Ioi 0 : Set ℝ), ∀ z ∈ U,
      HasDerivAt (fun x => F x t) (D z t) z := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun t ht z hz => ?_)
    have ht' : 0 < t := ht
    have H : HasDerivAt (fun x : ℂ => (t : ℂ) + x) 1 z := (hasDerivAt_id z).const_add _
    have Hpow := H.cpow_const (c := -s) (add_mem_slitPlane_of_nonneg (hslit hz) ht'.le)
    have H' := Hpow.const_mul ((t : ℂ) ^ ((a : ℂ) - 1))
    simpa only [F, D, mul_one, show -s - 1 = -(s + 1) by ring, mul_left_comm] using H'
  have hI := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU hm hi hd hb hD hderiv).2
  exact hI.differentiableAt.differentiableWithinAt

private theorem isPreconnected_loopWick_slitPlane : IsPreconnected slitPlane := by
  have hs : StarConvex ℝ (1 : ℂ) slitPlane := by
    intro z hz a b ha hb hab
    rw [mem_slitPlane_iff]
    simp only [add_re, add_im, smul_re, smul_im, one_re, one_im, smul_eq_mul,
      mul_one, mul_zero, zero_add]
    rcases mem_slitPlane_iff.mp hz with h | h
    · left
      by_cases hb' : b = 0
      · simp [hb']; linarith
      · positivity
    · by_cases hb' : b = 0
      · left
        simp [hb']; linarith
      · exact Or.inr (mul_ne_zero hb' h)
  exact (hs.isPathConnected one_mem_slitPlane).isConnected.isPreconnected

/-- P1.1 complex Beta integral on the slit plane. -/
theorem integral_Ioi_rpow_mul_add_cpow {a : ℝ} {s : ℂ} (ha : 0 < a) (has : a < s.re)
    {w : ℂ} (hw : w ∈ slitPlane) :
    ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((a : ℂ) - 1) * ((t : ℂ) + w) ^ (-s) =
      w ^ ((a : ℂ) - s) * (Gamma a * Gamma (s - a) / Gamma s) := by
  let f (z : ℂ) := ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((a : ℂ) - 1) * ((t : ℂ) + z) ^ (-s)
  let g (z : ℂ) := z ^ ((a : ℂ) - s) * (Gamma a * Gamma (s - a) / Gamma s)
  have hf : AnalyticOnNhd ℂ f slitPlane :=
    (differentiableOn_beta_shift ha has).analyticOnNhd isOpen_slitPlane
  have hg : AnalyticOnNhd ℂ g slitPlane := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_slitPlane
    exact DifferentiableAt.differentiableWithinAt
      (((differentiableAt_id (𝕜 := ℂ) (x := z)).cpow_const hz).mul_const _)
  refine hf.eqOn_of_preconnected_of_mem_closure hg isPreconnected_loopWick_slitPlane
    one_mem_slitPlane ?_ hw
  rw [Metric.mem_closure_iff]
  intro ε hε
  refine ⟨((1 + ε / 2 : ℝ) : ℂ), ⟨integral_beta_of_pos_shift ha has (by positivity), ?_⟩, ?_⟩
  · simp only [mem_singleton_iff]
    exact fun h => by
      have := congrArg Complex.re h
      simp only [ofReal_re, one_re] at this
      linarith
  · rw [← ofReal_one, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs, show
      (1 : ℝ) - (1 + ε / 2) = -(ε / 2) by ring, abs_neg, abs_of_pos (by positivity)]
    linarith

end QED.Integration.LoopWick
