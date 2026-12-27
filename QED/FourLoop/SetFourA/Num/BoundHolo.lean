/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integrals of holomorphic functions depending on parameters

If `F x a` is holomorphic in `x` on a neighbourhood of `x₀`, in a complex normed space of finite
dimension, measurable in `a` and dominated by an integrable function, then its integral over `a` is
differentiable at `x₀` (`differentiableAt_integral`). For a jointly continuous integrand and a
compact set of parameters `a` the domination is automatic (`differentiableAt_integral_compact`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric

namespace QED.FourLoop.SetFourA.Num.Bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The Fréchet derivative depends measurably on the parameter. -/
theorem aestronglyMeasurable_fderiv_param [FiniteDimensional ℂ E] {F : E → α → ℂ} {x₀ : E}
    {s : Set E} (hs : s ∈ 𝓝 x₀) (hm : ∀ x ∈ s, AEStronglyMeasurable (F x) μ)
    (hd : ∀ᵐ a ∂μ, DifferentiableAt ℂ (fun x ↦ F x a) x₀) :
    AEStronglyMeasurable (fun a ↦ fderiv ℂ (fun x ↦ F x a) x₀) μ := by
  have dir : ∀ e : E, AEStronglyMeasurable (fun a ↦ fderiv ℂ (fun x ↦ F x a) x₀ e) μ := by
    intro e
    -- the difference quotients along the sequence `1 / (n + 1)`
    have h0 : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
      have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [Function.comp_def] using this
    have hx : Tendsto (fun n : ℕ ↦ x₀ + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) • e) atTop (𝓝 x₀) := by
      have := (h0.smul_const e).const_add x₀
      simpa using this
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hx.eventually hs)
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (n : ℕ) a ↦ ((1 / (((n + N : ℕ) : ℝ) + 1) : ℝ) : ℂ)⁻¹ •
        (F (x₀ + ((1 / (((n + N : ℕ) : ℝ) + 1) : ℝ) : ℂ) • e) a - F x₀ a)) (fun n ↦ ?_) ?_
    · exact (((hm _ (hN _ (Nat.le_add_left N n))).sub (hm _ (mem_of_mem_nhds hs))).const_smul
        ((1 / (((n + N : ℕ) : ℝ) + 1) : ℝ) : ℂ)⁻¹).congr (Eventually.of_forall fun a ↦ rfl)
    · filter_upwards [hd] with a ha
      have h1 := (HasFDerivAt.hasLineDerivAt ha.hasFDerivAt e).tendsto_slope_zero
      have h2 : Tendsto (fun n : ℕ ↦ ((1 / (((n + N : ℕ) : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨h0.comp (tendsto_add_atTop_nat N), ?_⟩
        refine Eventually.of_forall fun n ↦ ?_
        have : (0 : ℝ) < 1 / (((n + N : ℕ) : ℝ) + 1) := by positivity
        exact Complex.ofReal_ne_zero.2 this.ne'
      have := h1.comp h2
      simpa [Function.comp_def] using this
  let b := Module.finBasis ℂ E
  have e : (fun a ↦ fderiv ℂ (fun x ↦ F x a) x₀) = fun a ↦
      ∑ i, ContinuousLinearMap.smulRightL ℂ E ℂ (LinearMap.toContinuousLinearMap (b.coord i))
        (fderiv ℂ (fun x ↦ F x a) x₀ (b i)) := by
    funext a
    refine ContinuousLinearMap.ext fun v ↦ ?_
    conv_lhs => rw [← b.sum_repr v, map_sum]
    simp
  rw [e]
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ ?_
  exact (ContinuousLinearMap.continuous _).comp_aestronglyMeasurable (dir (b i))

/-- **Holomorphy of an integral with a parameter.** -/
theorem differentiableAt_integral [FiniteDimensional ℂ E] {F : E → α → ℂ} {x₀ : E} {s : Set E}
    {B : α → ℝ} (hs : s ∈ 𝓝 x₀) (hm : ∀ x ∈ s, AEStronglyMeasurable (F x) μ)
    (hB : Integrable B μ) (hF : ∀ᵐ a ∂μ, ∀ x ∈ s, ‖F x a‖ ≤ B a)
    (hd : ∀ᵐ a ∂μ, ∀ x ∈ s, DifferentiableAt ℂ (fun x ↦ F x a) x) :
    DifferentiableAt ℂ (fun x ↦ ∫ a, F x a ∂μ) x₀ := by
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hs
  have hR : 0 < ε / 2 := by positivity
  have sub : ∀ x ∈ ball x₀ (ε / 2), ball x (ε / 2) ⊆ s := fun x hx ↦
    (ball_subset_ball' (by linarith [mem_ball.1 hx])).trans hεs
  have x₀s : x₀ ∈ s := mem_of_mem_nhds hs
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ)
    (F' := fun x a ↦ fderiv ℂ (fun x ↦ F x a) x) (bound := fun a ↦ 2 * B a / (ε / 2))
    (ball_mem_nhds x₀ hR) (mem_of_superset hs hm) (hB.mono' (hm x₀ x₀s) ?_)
    (aestronglyMeasurable_fderiv_param hs hm ?_) ?_ ((hB.const_mul 2).div_const _)
    ?_).differentiableAt
  · filter_upwards [hF] with a ha using ha x₀ x₀s
  · filter_upwards [hd] with a ha using ha x₀ x₀s
  · filter_upwards [hF, hd] with a ha hda x hx
    refine Complex.norm_fderiv_le_div_of_mapsTo_ball
      (fun y hy ↦ (hda y (sub x hx hy)).differentiableWithinAt) (fun y hy ↦ ?_) hR
    rw [mem_closedBall, dist_eq_norm]
    have h1 := ha y (sub x hx hy)
    have h2 := ha x (sub x hx (mem_ball_self hR))
    exact (norm_sub_le _ _).trans (by linarith)
  · filter_upwards [hd] with a ha x hx
    exact (ha x (sub x hx (mem_ball_self hR))).hasFDerivAt

/-- The same for an integrand which is continuous near a compact set of the variables `a`, in a
space of finite measure on this set. -/
theorem differentiableAt_integral_compact [FiniteDimensional ℂ E] [TopologicalSpace α]
    [OpensMeasurableSpace α] [SecondCountableTopology α] [TopologicalSpace.PseudoMetrizableSpace α]
    {K A : Set α} (hK : IsCompact K) (hAK : A ⊆ K) (hA : MeasurableSet A) (hμ : μ A ≠ ⊤)
    {F : E → α → ℂ} {x₀ : E}
    (hc : ∀ a ∈ K, ContinuousAt (fun p : E × α ↦ F p.1 p.2) (x₀, a))
    (hd : ∀ᶠ x in 𝓝 x₀, ∀ a ∈ K, DifferentiableAt ℂ (fun x ↦ F x a) x)
    (hm : ∀ᶠ x in 𝓝 x₀, ContinuousOn (F x) K) :
    DifferentiableAt ℂ (fun x ↦ ∫ a in A, F x a ∂μ) x₀ := by
  -- a uniform bound near the compact set
  have hb : ∃ C : ℝ, ∀ᶠ x in 𝓝 x₀, ∀ a ∈ K, ‖F x a‖ ≤ C := by
    refine hK.induction_on (p := fun S ↦ ∃ C : ℝ, ∀ᶠ x in 𝓝 x₀, ∀ a ∈ S, ‖F x a‖ ≤ C)
      ⟨0, by simp⟩ ?_ ?_ ?_
    · rintro S T hST ⟨C, hC⟩
      exact ⟨C, hC.mono fun x hx a ha ↦ hx a (hST ha)⟩
    · rintro S T ⟨C, hC⟩ ⟨D, hD⟩
      refine ⟨max C D, ?_⟩
      filter_upwards [hC, hD] with x h₁ h₂ a ha
      rcases ha with ha | ha
      · exact (h₁ a ha).trans (le_max_left _ _)
      · exact (h₂ a ha).trans (le_max_right _ _)
    · intro a ha
      have h1 := (hc a ha).norm.eventually_lt_const (lt_add_one ‖F x₀ a‖)
      rw [nhds_prod_eq] at h1
      obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 h1
      exact ⟨{y | q y}, mem_nhdsWithin_of_mem_nhds hq, ‖F x₀ a‖ + 1,
        hp.mono fun x hx y hy ↦ (hpq hx hy).le⟩
  obtain ⟨C, hC⟩ := hb
  have : IsFiniteMeasure (μ.restrict A) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hμ.lt_top⟩
  refine differentiableAt_integral (B := fun _ ↦ C) ((hC.and hd).and hm) (fun x hx ↦ ?_)
    (integrable_const C) ?_ ?_
  · exact (hx.2.mono hAK).aestronglyMeasurable hA
  · exact (ae_restrict_iff' hA).2 (Eventually.of_forall fun a ha x hx ↦ hx.1.1 a (hAK ha))
  · exact (ae_restrict_iff' hA).2 (Eventually.of_forall fun a ha x hx ↦ hx.1.2 a (hAK ha))

/-- The same for the integral over the unit interval. -/
theorem differentiableAt_integral_unit [FiniteDimensional ℂ E] {F : E → ℝ → ℂ} {x₀ : E}
    (hc : ∀ a ∈ Icc (0 : ℝ) 1, ContinuousAt (fun p : E × ℝ ↦ F p.1 p.2) (x₀, a))
    (hd : ∀ᶠ x in 𝓝 x₀, ∀ a ∈ Icc (0 : ℝ) 1, DifferentiableAt ℂ (fun x ↦ F x a) x)
    (hm : ∀ᶠ x in 𝓝 x₀, ContinuousOn (F x) (Icc 0 1)) :
    DifferentiableAt ℂ (fun x ↦ ∫ a in (0 : ℝ)..1, F x a) x₀ := by
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact differentiableAt_integral_compact isCompact_Icc Ioc_subset_Icc_self measurableSet_Ioc
    (by simp) hc hd hm

/-- An open condition which holds on a compact set of the variable holds there also for the nearby
parameters. -/
theorem eventually_forall_mem_compact {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {K : Set Y} (hK : IsCompact K) {D : X → Y → Z} {S : Set Z} (hS : IsOpen S)
    {x₀ : X} (hD : Continuous fun p : X × Y ↦ D p.1 p.2) (h : ∀ a ∈ K, D x₀ a ∈ S) :
    ∀ᶠ x in 𝓝 x₀, ∀ a ∈ K, D x a ∈ S :=
  hK.eventually_forall_of_forall_eventually fun a ha ↦
    hD.continuousAt.eventually (hS.mem_nhds (h a ha))

end QED.FourLoop.SetFourA.Num.Bound
