/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.PowerCounting.PolarShear

@[expose] public section

open Filter Topology MeasureTheory Set
open QED.PowerCounting.Polarization

namespace QED.Textbook

noncomputable section

private theorem boundary_up {H : ℝ → ℂ} (h : Tendsto H atTop (𝓝 0)) (z : ℝ) :
    Tendsto (fun R : ℝ => ∫ u in R-z..R, H u) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (|z| + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨M, hM⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h δ hδ)
  filter_upwards [eventually_ge_atTop (M + |z|)] with R hR
  rw [dist_zero_right]
  have hb : ‖∫ u in R-z..R, H u‖ ≤ δ * |z| := by
    have hu := intervalIntegral.norm_integral_le_of_norm_le_const (a := R-z) (b := R)
      (f := H) (C := δ) (fun u hu => ?_)
    · simpa [show R - (R-z) = z by ring] using hu
    · have hmin : M ≤ min (R-z) R := by
        exact le_min (by linarith [le_abs_self z]) (by linarith [abs_nonneg z])
      have hu' : min (R-z) R < u := hu.1
      exact le_of_lt (by simpa only [dist_zero_right] using hM u (hmin.trans hu'.le))
  refine hb.trans_lt ?_
  dsimp [δ]
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

private theorem boundary_down {H : ℝ → ℂ} (h : Tendsto H atBot (𝓝 0)) (z : ℝ) :
    Tendsto (fun R : ℝ => ∫ u in R-z..R, H u) atBot (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (|z| + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨M, hM⟩ := eventually_atBot.mp (Metric.tendsto_nhds.mp h δ hδ)
  filter_upwards [eventually_le_atBot (M - |z|)] with R hR
  rw [dist_zero_right]
  have hb : ‖∫ u in R-z..R, H u‖ ≤ δ * |z| := by
    have hu := intervalIntegral.norm_integral_le_of_norm_le_const (a := R-z) (b := R)
      (f := H) (C := δ) (fun u hu => ?_)
    · simpa [show R - (R-z) = z by ring] using hu
    · have hmax : max (R-z) R ≤ M := by
        exact max_le (by linarith [neg_abs_le z]) (by linarith [abs_nonneg z])
      have hu' : u ≤ max (R-z) R := hu.2
      exact le_of_lt (by simpa only [dist_zero_right] using hM u (hu'.trans hmax))
  refine hb.trans_lt ?_
  dsimp [δ]
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

/-- The integral of an absolutely integrable finite difference along a line is zero if the
continuous primitive tends to zero at both ends. The primitive itself need not be integrable. -/
theorem integral_finite_difference {H : ℝ → ℂ} (hc : Continuous H)
    (hlo : Tendsto H atBot (𝓝 0)) (hhi : Tendsto H atTop (𝓝 0)) (z : ℝ)
    (hi : Integrable (fun u => H (u-z) - H u)) :
    ∫ u, (H (u-z) - H u) = 0 := by
  have ht := intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  have hl : Tendsto (fun R : ℝ => ∫ u in -R-z.. -R, H u) atTop (𝓝 0) :=
    (boundary_down hlo z).comp tendsto_neg_atTop_atBot
  have hr := boundary_up hhi z
  have he (R : ℝ) : (∫ u in -R..R, H (u-z) - H u) =
      (∫ u in -R-z.. -R, H u) - ∫ u in R-z..R, H u := by
    have hshift : Continuous (fun u : ℝ => H (u-z)) :=
      hc.comp (continuous_id.sub continuous_const)
    rw [intervalIntegral.integral_sub (hshift.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
    simp only [sub_eq_add_neg, intervalIntegral.integral_comp_add_right]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (-R + -z) (-R))
      (hc.intervalIntegrable (μ := volume) (-R) R)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (-R + -z) (R + -z))
      (hc.intervalIntegrable (μ := volume) (R + -z) R)
    linear_combination h2 - h1
  have hzero := (hl.sub hr).congr fun R => (he R).symm
  exact tendsto_nhds_unique ht (by simpa only [sub_self, id_eq] using hzero)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {μ : Measure E} [SFinite μ]
  [μ.IsAddRightInvariant]

/-- A finite difference in a selected loop-momentum coordinate integrates to zero. Absolute
integrability is required only for the difference, and decay only along that coordinate. -/
theorem finite_difference_by_lines (d : E) (p : E → ℝ) (hm : Measurable p)
    (ht : ∀ x z, p (x + z • d) = p x + z)
    {f : E → ℂ} (hf : Integrable f μ) (H : E → ℝ → ℂ) (z : ℝ)
    (hc : ∀ x, Continuous (H x))
    (he : ∀ x u, f (x + u • d) = H x (u-z) - H x u)
    (ha : ∀ x, Tendsto (H x) atBot (𝓝 0)) (hb : ∀ x, Tendsto (H x) atTop (𝓝 0)) :
    (∫ x, f x ∂μ) = 0 := by
  obtain ⟨hi, hv⟩ := sheared_integral d p hm ht hf
  rw [← hv, integral_prod _ hi]
  apply integral_eq_zero_of_ae (μ := μ)
  filter_upwards [hi.prod_right_ae] with x hx
  let K (u : ℝ) := H x u * window (-p x)
  have hk : (fun u => f (x + u • d) * window (-p x)) =
      fun u => K (u-z) - K u := by
    funext u
    rw [he, sub_mul]
  change Integrable (fun u : ℝ => f (x + u • d) * window (-p x)) volume at hx
  change (∫ u : ℝ, f (x + u • d) * window (-p x)) = 0
  rw [hk] at hx ⊢
  exact integral_finite_difference (H := K) ((hc x).mul continuous_const)
    (by simpa [K] using (ha x).mul_const (window (-p x)))
    (by simpa [K] using (hb x).mul_const (window (-p x))) z hx

end

end QED.Textbook

end
