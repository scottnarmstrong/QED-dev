/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# A function with an analytic derivative is analytic

`analyticAt_real_primitive`: a real analytic germ has an analytic primitive.
`analyticAt_of_deriv_punctured`: a function that is continuous at `x` and has near `x`, except at
`x` itself, an analytic derivative, is analytic at `x`.
-/

public section

open Filter Topology Set Metric

namespace QED.Polylog

theorem analyticAt_real_primitive {H : ℝ → ℝ} {x₀ : ℝ} (h : AnalyticAt ℝ H x₀) :
    ∃ P : ℝ → ℝ, AnalyticAt ℝ P x₀ ∧ ∀ᶠ x in 𝓝 x₀, HasDerivAt P (H x) x := by
  obtain ⟨p, r, hp⟩ := h
  obtain ⟨ρ, h0, h1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
  have hρ : (0 : ℝ) < ρ := by exact_mod_cast h0
  obtain ⟨C, -, hC⟩ := p.norm_mul_pow_le_of_lt_radius (h1.trans_le hp.r_le)
  let q : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun n => (p.coeff n : ℂ)
  have hq : (ρ : ENNReal) ≤ q.radius := by
    refine q.le_radius_of_bound C fun n => ?_
    have e : ‖q n‖ = ‖p n‖ := by
      rw [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real,
        FormalMultilinearSeries.norm_apply_eq_norm_coef]
    rw [e]
    exact hC n
  have hs := (q.hasFPowerSeriesOnBall (h0.trans_le hq)).mono h0 hq
  have hd : DifferentiableOn ℂ q.sum (ball 0 ρ) := by
    have := hs.differentiableOn
    rwa [Metric.eball_coe] at this
  obtain ⟨F, hF⟩ := hd.isExactOn_ball
  have hFa : AnalyticAt ℂ F ((0 : ℝ) : ℂ) :=
    DifferentiableOn.analyticAt (s := ball 0 ρ)
      (fun z hz => (hF z hz).differentiableAt.differentiableWithinAt)
      (isOpen_ball.mem_nhds (by simpa using hρ))
  refine ⟨fun x => (F ((x - x₀ : ℝ) : ℂ)).re, ?_, ?_⟩
  · have h2 : AnalyticAt ℝ (fun x : ℝ => (F x).re) (x₀ - x₀) := by
      rw [sub_self]; exact hFa.re_ofReal
    exact h2.comp (f := fun x : ℝ => x - x₀) (by fun_prop)
  · filter_upwards [ball_mem_nhds x₀ hρ] with x hx
    have hx' : |x - x₀| < ρ := by simpa [Real.dist_eq] using hx
    have hz : ((x - x₀ : ℝ) : ℂ) ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff, Complex.norm_real]; exact hx'
    have h3 := (hF _ hz).real_of_complex.scomp x ((hasDerivAt_id x).sub_const x₀)
    refine h3.congr_deriv ?_
    have h4 : HasSum (fun n => (p.coeff n : ℂ) * ((x - x₀ : ℝ) : ℂ) ^ n)
        (q.sum ((x - x₀ : ℝ) : ℂ)) := by
      have h5 := hs.hasSum (y := ((x - x₀ : ℝ) : ℂ)) (by rwa [Metric.eball_coe])
      rw [zero_add] at h5
      refine h5.congr_fun fun n => ?_
      simp [q, mul_comm]
    have h6 : HasSum (fun n => (x - x₀) ^ n • p.coeff n) (H (x₀ + (x - x₀))) := by
      have h7 := hp.hasSum (y := x - x₀) (by
        refine Metric.eball_subset_eball h1.le ?_
        rw [Metric.eball_coe, mem_ball_zero_iff]
        exact hx')
      exact h7.congr_fun fun n => (p.apply_eq_pow_smul_coeff).symm
    have h8 : HasSum (fun n => (p.coeff n : ℂ) * ((x - x₀ : ℝ) : ℂ) ^ n) ((H x : ℝ) : ℂ) := by
      rw [add_sub_cancel] at h6
      refine (Complex.hasSum_ofReal.2 h6).congr_fun fun n => ?_
      push_cast [smul_eq_mul]
      ring
    simp only [one_smul]
    rw [h4.unique h8, Complex.ofReal_re]

/-- **Continuous with an analytic derivative off the point.** -/
theorem analyticAt_of_deriv_punctured {f H : ℝ → ℝ} {x₀ : ℝ} (hH : AnalyticAt ℝ H x₀)
    (hf : ContinuousAt f x₀) (hd : ∀ᶠ x in 𝓝[≠] x₀, HasDerivAt f (H x) x) :
    AnalyticAt ℝ f x₀ := by
  obtain ⟨P, hP, hP'⟩ := analyticAt_real_primitive hH
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1
    ((eventually_nhdsWithin_iff.1 hd).and hP')
  have hc : ContinuousAt (fun x => f x - P x) x₀ := hf.sub hP.continuousAt
  have hd' (x : ℝ) (hx : dist x x₀ < ε) (hne : x ≠ x₀) :
      HasDerivAt (fun x => f x - P x) 0 x :=
    (((h hx).1 hne).sub (h hx).2).congr_deriv (sub_self _)
  refine (hP.add (analyticAt_const (v := f x₀ - P x₀))).congr ?_
  filter_upwards [ball_mem_nhds x₀ hε] with x hx
  have hsub : uIcc x₀ x ⊆ ball x₀ ε := by
    rw [← segment_eq_uIcc]
    exact (convex_ball x₀ ε).segment_subset (mem_ball_self hε) hx
  have h1 := MeasureTheory.integral_eq_of_hasDerivAt_off_countable (fun x => f x - P x)
    (fun _ => 0) (countable_singleton x₀) (fun t ht => ?_) (fun t ht => ?_)
    (intervalIntegrable_const (μ := MeasureTheory.volume) (a := x₀) (b := x))
  · rw [intervalIntegral.integral_zero] at h1
    simp only [Pi.add_apply]
    linarith
  · by_cases hne : t = x₀
    · rw [hne]; exact hc.continuousWithinAt
    · exact (hd' t (hsub ht) hne).continuousAt.continuousWithinAt
  · exact hd' t (hsub (Ioo_subset_Icc_self ht.1)) ht.2

end QED.Polylog

end
