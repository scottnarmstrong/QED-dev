/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Limits of continued combinations of dimensionally regularized integrals

The label identity is used on the filter where the continued values are
defined. Domination and pointwise convergence concern the merged integrand.
This permits cancellation among labels before applying dominated convergence.
-/

public section

open Filter MeasureTheory Topology

namespace QED.DimReg.CrossedBridge

/-- A continued label combination has the integral of the pointwise limit of its merged
integrand as its limit, on any countably generated filter of dimensions where the continuation
identity holds eventually. -/
theorem tendsto_labelCombination_of_merged_integrand
    {ι κ Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {l : Filter ι} [l.IsCountablyGenerated] (labels : Finset κ)
    (coefficient value : ι → κ → ℂ) (merged : ι → Ω → ℂ) (limitIntegrand : Ω → ℂ)
    {g : Ω → ℝ} (hg : Integrable g μ)
    (hmeas : ∀ᶠ d in l, AEStronglyMeasurable (merged d) μ)
    (hbound : ∀ᶠ d in l, ∀ᵐ y ∂μ, ‖merged d y‖ ≤ g y)
    (hlim : ∀ᵐ y ∂μ, Tendsto (fun d => merged d y) l (𝓝 (limitIntegrand y)))
    (hbridge : ∀ᶠ d in l, (∑ j ∈ labels, coefficient d j * value d j) = ∫ y, merged d y ∂μ) :
    Tendsto (fun d => ∑ j ∈ labels, coefficient d j * value d j) l
      (𝓝 (∫ y, limitIntegrand y ∂μ)) :=
  (tendsto_integral_filter_of_dominated_convergence g hmeas hbound hg hlim).congr'
    (hbridge.mono fun _ h => h.symm)

/-- For a finite sum of integrands with termwise pointwise limits, a majorant
for the sum suffices for convergence of the combined scalar values. -/
theorem tendsto_labelCombination_of_termwise_limit
    {ι κ Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {l : Filter ι} [l.IsCountablyGenerated] (labels : Finset κ)
    (coefficient value : ι → κ → ℂ) (term : ι → κ → Ω → ℂ)
    (limitCoeff : κ → ℂ) (limitTerm : κ → Ω → ℂ) {g : Ω → ℝ} (hg : Integrable g μ)
    (hmeas : ∀ᶠ d in l,
      AEStronglyMeasurable (fun y => ∑ j ∈ labels, coefficient d j * term d j y) μ)
    (hbound : ∀ᶠ d in l, ∀ᵐ y ∂μ, ‖∑ j ∈ labels, coefficient d j * term d j y‖ ≤ g y)
    (hlim : ∀ᵐ y ∂μ, ∀ j ∈ labels,
      Tendsto (fun d => coefficient d j * term d j y) l (𝓝 (limitCoeff j * limitTerm j y)))
    (hbridge : ∀ᶠ d in l, (∑ j ∈ labels, coefficient d j * value d j) =
      ∫ y, ∑ j ∈ labels, coefficient d j * term d j y ∂μ) :
    Tendsto (fun d => ∑ j ∈ labels, coefficient d j * value d j) l
      (𝓝 (∫ y, ∑ j ∈ labels, limitCoeff j * limitTerm j y ∂μ)) := by
  refine tendsto_labelCombination_of_merged_integrand labels coefficient value
    (fun d y => ∑ j ∈ labels, coefficient d j * term d j y)
    (fun y => ∑ j ∈ labels, limitCoeff j * limitTerm j y) hg hmeas hbound ?_ hbridge
  filter_upwards [hlim] with y hy
  exact tendsto_finsetSum labels hy

end QED.DimReg.CrossedBridge
