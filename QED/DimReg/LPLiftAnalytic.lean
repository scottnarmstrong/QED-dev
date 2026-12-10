/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.TwoLoopSELine
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import QED.DimReg.CubeMellin
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Topology.Metrizable.Basic

/-!
# Continuation and dominated holomorphy for the parent integral

The identity theorem transfers equality at large real part to a punctured limit.
A countable dense subset of a parameter disc turns pointwise almost-everywhere
domination into a common almost-everywhere bound for analytic sections.
-/

public section

open Complex Filter Topology Set MeasureTheory Metric
open QED.DimReg.TwoLoopSESector (atRe halfPlane exists_open_of_atRe eventually_re_gt)

namespace QED.DimReg.LPLift

/-- Agreement at large real part determines the punctured limit at zero. -/
theorem tendsto_nhdsNE_of_eventuallyEq_atRe {C I : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hC : MeromorphicOn C halfPlane)
    (hI : AnalyticOnNhd ℂ I {l : ℂ | -δ < l.re})
    (hEq : ∀ᶠ l in atRe, C l = I l) :
    Tendsto C (𝓝[≠] 0) (𝓝 (I 0)) := by
  let U : Set ℂ := {l | -δ < l.re}
  have hsub : U ⊆ halfPlane := fun l hl => lt_of_le_of_lt (neg_le_neg hδ1) hl
  have hzero : (0 : ℂ) ∈ U := by simpa [U] using hδ
  obtain ⟨V, hV, hne, _, hVU⟩ := exists_open_of_atRe (hEq.and (eventually_re_gt (-δ)))
  have he := eventuallyEq_nhdsNE_of_meromorphicOn (hC.mono_set hsub)
    (fun l hl => (hI l hl).meromorphicAt) (convex_halfSpace_re_gt (-δ)).isPreconnected
    (fun l hl => (hVU l hl).2) hV hne (fun l hl => (hVU l hl).1) hzero
  exact ((hI 0 hzero).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he.symm

/-- A locally dominated integral of analytic sections is analytic in the parameter. -/
theorem analyticOnNhd_integral_of_dominated {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Set ℂ} (hU : IsOpen U) {f : ℂ → Ω → ℂ}
    (hmeas : ∀ l ∈ U, AEStronglyMeasurable (f l) μ)
    (hf : ∀ᵐ z ∂μ, AnalyticOnNhd ℂ (fun l => f l z) U)
    (hdom : ∀ l₀ ∈ U, ∃ r > 0, ∃ g : Ω → ℝ, Integrable g μ ∧
      ∀ l ∈ Metric.ball l₀ r, ∀ᵐ z ∂μ, ‖f l z‖ ≤ g z) :
    AnalyticOnNhd ℂ (fun l => ∫ z, f l z ∂μ) U := by
  refine DifferentiableOn.analyticOnNhd (fun l hl => ?_) hU
  obtain ⟨r, hr, g, hg, hbound⟩ := hdom l hl
  obtain ⟨R, hR, hsmall⟩ :=
    Metric.mem_nhds_iff.mp (inter_mem (hU.mem_nhds hl) (ball_mem_nhds l hr))
  have hs := TopologicalSpace.IsSeparable.of_separableSpace (ball l R)
  obtain ⟨D, hD, hcount, hdense⟩ := hs.exists_countable_dense_subset
  let : Countable D := hcount.to_subtype
  have hDae : ∀ᵐ z ∂μ, ∀ w : D, ‖f w z‖ ≤ g z :=
    ae_all_iff.mpr fun w => hbound w (hsmall (hD w.property)).2
  refine (differentiableAt_integral_of_holomorphic hR hg
    (fun w hw => hmeas w (hsmall hw).1) ?_ ?_).differentiableWithinAt
  · filter_upwards [hf, hDae] with z hz hzD w hw
    refine ContinuousWithinAt.closure_le (hdense hw)
      ((hz w (hsmall hw).1).continuousAt.norm.continuousWithinAt)
      continuousWithinAt_const (fun v hv => hzD ⟨v, hv⟩)
  · filter_upwards [hf] with z hz w hw
    exact (hz w (hsmall hw).1).differentiableAt.differentiableWithinAt

/-- The nonreal approach filter at four is nontrivial. -/
theorem nonreal_nhdsWithin_neBot : (𝓝[{d : ℂ | d.im ≠ 0}] (4 : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  change (4 : ℂ) ∈ closure (im ⁻¹' ({0}ᶜ : Set ℝ))
  rw [closure_preimage_im, closure_compl, interior_singleton]
  simp

end QED.DimReg.LPLift
