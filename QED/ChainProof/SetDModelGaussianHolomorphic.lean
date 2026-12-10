/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Holomorphic integrals with a locally uniform bound

For Gaussian contour shifts the Mellin-free integrands are entire in the
shift parameter. A Cauchy bound supplies the dominated first derivative.
-/

public section

open Complex Filter Metric MeasureTheory Set
open scoped Topology

namespace QED.ChainProof.SetDModel

/-- A locally uniformly integrably bounded holomorphic integrand has a
holomorphic integral. -/
theorem sdModel_differentiable_integral_of_holomorphic {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (F : ℂ → X → ℂ) (hF : Continuous fun q : X × ℂ => F q.2 q.1)
    (hd : ∀ x, Differentiable ℂ (fun w => F w x))
    (hbound : ∀ w : ℂ, ∃ r : ℝ, 0 < r ∧ ∃ B : X → ℝ, Integrable B μ ∧
      ∀ z ∈ closedBall w (2 * r), ∀ x, ‖F z x‖ ≤ B x) :
    Differentiable ℂ (fun w => ∫ x, F w x ∂μ) := by
  intro w
  obtain ⟨r, hr, B, hB, hbound⟩ := hbound w
  let G (z : ℂ) (x : X) := deriv (fun z' => F z' x) z
  have hm (z : ℂ) : Measurable (F z) :=
    (hF.comp (continuous_id.prodMk continuous_const)).measurable
  have hg (z : ℂ) : Measurable (G z) := by
    exact (measurable_deriv_with_param (f := fun x z => F z x) hF).comp
      (measurable_id.prodMk measurable_const)
  have hw : w ∈ closedBall w (2 * r) := mem_closedBall_self (by positivity)
  have hi : Integrable (F w) μ := hB.mono' (hm w).aestronglyMeasurable
    (Eventually.of_forall fun x => hbound w hw x)
  have hderiv : ∀ z ∈ ball w r, ∀ x, ‖G z x‖ ≤ B x / r := by
    intro z hz x
    refine norm_deriv_le_of_forall_mem_sphere_norm_le hr
      ((hd x).differentiableOn.diffContOnCl) fun u hu => ?_
    apply hbound u _ x
    rw [mem_closedBall]
    have h₁ := dist_triangle u z w
    have hu' := mem_sphere.mp hu
    have hz' := mem_ball.mp hz
    linarith only [h₁, hu', hz']
  exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := ball w r)
    (ball_mem_nhds w hr) (Eventually.of_forall fun z => (hm z).aestronglyMeasurable)
    hi (hg w).aestronglyMeasurable
    (Eventually.of_forall fun x z hz => hderiv z hz x)
    (hB.div_const r)
    (Eventually.of_forall fun x z _ => (hd x z).hasDerivAt)).2).differentiableAt

/-- An entire function which is constant on the real axis takes the same
value at any complex shift. -/
theorem sdModel_eq_const_of_realAxis {F : ℂ → ℂ} (hF : Differentiable ℂ F) (c : ℂ)
    (hreal : ∀ t : ℝ, F (t : ℂ) = c) : F = fun _ => c := by
  have h₁ : AnalyticOnNhd ℂ F univ := hF.differentiableOn.analyticOnNhd isOpen_univ
  have h₂ : AnalyticOnNhd ℂ (fun _ : ℂ => c) univ :=
    (differentiable_const c).differentiableOn.analyticOnNhd isOpen_univ
  have h₃ : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_nhdsWithin_of_tendsto_nhds ?_, ?_⟩
    · simpa only [ofReal_zero] using continuous_ofReal.tendsto 0
    · exact eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht => ofReal_ne_zero.mpr ht)
  exact AnalyticOnNhd.eq_of_frequently_eq h₁ h₂
    (h₃.frequently ((Eventually.of_forall hreal).frequently))

end QED.ChainProof.SetDModel
