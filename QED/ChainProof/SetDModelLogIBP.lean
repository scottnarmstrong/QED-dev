/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Constant-coefficient integration by parts on logarithmic coordinates

The Schwinger exponent raise becomes an operator of the form
`f ↦ f - c ∂ᵥ f` after absorbing the radial weight and the exponential
Jacobian into the density. A compactly supported test function lets us
transfer a whole list of such operators without needing absolute
integrability of the intermediate differentiated densities.
-/

public section

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace QED.ChainProof.SetDModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The constant-coefficient operator induced by one normalized Schwinger exponent raise. -/
@[expose] noncomputable def sdModelLogStep (s : ℝ × E) (f : E → ℂ) : E → ℂ :=
  fun x => f x - (s.1 : ℂ) * fderiv ℝ f x s.2

private noncomputable def logAdjoint (s : ℝ × E) (g : E → ℂ) : E → ℂ :=
  fun x => g x + (s.1 : ℂ) * fderiv ℝ g x s.2

private theorem contDiff_logStep (s : ℝ × E) {f : E → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (sdModelLogStep s f) := by
  exact hf.sub (contDiff_const.mul ((hf.fderiv_right (by simp)).clm_apply contDiff_const))

private theorem contDiff_logAdjoint (s : ℝ × E) {g : E → ℂ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (logAdjoint s g) := by
  exact hg.add (contDiff_const.mul ((hg.fderiv_right (by simp)).clm_apply contDiff_const))

private theorem hasCompactSupport_logAdjoint (s : ℝ × E) {g : E → ℂ}
    (hg : HasCompactSupport g) : HasCompactSupport (logAdjoint s g) :=
  hg.add (hg.fderiv_apply ℝ s.2).mul_left

section Integrals

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

private theorem integral_logStep_mul (s : ℝ × E) {f g : E → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    (∫ x, sdModelLogStep s f x * g x ∂μ) = ∫ x, f x * logAdjoint s g x ∂μ := by
  let df x := fderiv ℝ f x s.2
  let dg x := fderiv ℝ g x s.2
  have hc' : HasCompactSupport dg := hc.fderiv_apply ℝ s.2
  have hdf : Continuous df := (hf.fderiv_right (m := ∞) (by simp)).continuous.clm_apply
    continuous_const
  have hdg : Continuous dg := (hg.fderiv_right (m := ∞) (by simp)).continuous.clm_apply
    continuous_const
  have h1 : Integrable (fun x => df x * g x) μ :=
    (hdf.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  have h2 : Integrable (fun x => f x * dg x) μ :=
    (hf.continuous.mul hdg).integrable_of_hasCompactSupport hc'.mul_left
  have h3 : Integrable (fun x => f x * g x) μ :=
    (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (v := s.2) (B := ContinuousLinearMap.mul ℝ ℂ) h1 h2 h3
    (fun x _ => (hf.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt s.2)
    (fun x _ => (hg.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt s.2)
  change (∫ x, f x * dg x ∂μ) = -(∫ x, df x * g x ∂μ) at h
  have hl (x : E) :
      sdModelLogStep s f x * g x = f x * g x - (s.1 : ℂ) * (df x * g x) := by
    unfold sdModelLogStep df
    ring
  have hr (x : E) :
      f x * logAdjoint s g x = f x * g x + (s.1 : ℂ) * (f x * dg x) := by
    unfold logAdjoint dg
    ring
  simp_rw [hl, hr]
  rw [integral_sub h3 (h1.const_mul _), integral_add h3 (h2.const_mul _),
    integral_const_mul, integral_const_mul, h]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem contDiff_foldAdjoint (steps : List (ℝ × E)) {g : E → ℂ}
    (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (steps.foldr logAdjoint g) := by
  induction steps with
  | nil => exact hg
  | cons s steps ih => exact contDiff_logAdjoint s ih

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem hasCompactSupport_foldAdjoint (steps : List (ℝ × E)) {g : E → ℂ}
    (hg : HasCompactSupport g) :
    HasCompactSupport (steps.foldr logAdjoint g) := by
  induction steps with
  | nil => exact hg
  | cons s steps ih => exact hasCompactSupport_logAdjoint s ih

private theorem integral_foldLogStep_mul (steps : List (ℝ × E)) {f g : E → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    (∫ x, steps.foldl (fun f s => sdModelLogStep s f) f x * g x ∂μ) =
      ∫ x, f x * steps.foldr logAdjoint g x ∂μ := by
  induction steps generalizing f with
  | nil => rfl
  | cons s steps ih =>
    rw [List.foldl_cons, ih (contDiff_logStep s hf), List.foldr_cons]
    exact integral_logStep_mul s hf (contDiff_foldAdjoint steps hg)
      (hasCompactSupport_foldAdjoint steps hc)

end Integrals

private noncomputable def logAdjointParam (s : ℝ × E) (g : ℝ × E → ℂ) : ℝ × E → ℂ :=
  fun q => g q + ((s.1 * q.1 : ℝ) : ℂ) * fderiv ℝ g q (0, s.2)

private theorem contDiff_logAdjointParam (s : ℝ × E) {g : ℝ × E → ℂ}
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (logAdjointParam s g) := by
  have hc : ContDiff ℝ ∞ (fun q : ℝ × E => ((s.1 * q.1 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)
  exact hg.add (hc.mul ((hg.fderiv_right (by simp)).clm_apply contDiff_const))

private theorem logAdjointParam_zero (s : ℝ × E) (g : ℝ × E → ℂ) (x : E) :
    logAdjointParam s g (0, x) = g (0, x) := by simp [logAdjointParam]

private theorem logAdjointParam_eq_zero (s : ℝ × E) (g : ℝ × E → ℂ) {K : Set E}
    (hK : IsClosed K) (hg : ∀ q, q.2 ∉ K → g q = 0) {q : ℝ × E} (hq : q.2 ∉ K) :
    logAdjointParam s g q = 0 := by
  have hn : ∀ᶠ p in 𝓝 q, p.2 ∉ K :=
    (hK.preimage continuous_snd).isOpen_compl.mem_nhds hq
  have he : g =ᶠ[𝓝 q] (fun _ => 0) := hn.mono hg
  rw [logAdjointParam, hg _ hq, he.fderiv_eq, fderiv_fun_const]
  simp

private theorem logAdjoint_rescale (s : ℝ × E) (r : ℝ) {g : ℝ × E → ℂ}
    (hg : ContDiff ℝ ∞ g) :
    logAdjoint s (fun x => g (r, r • x)) = fun x => logAdjointParam s g (r, r • x) := by
  funext x
  let L : E →L[ℝ] (ℝ × E) :=
    (0 : E →L[ℝ] ℝ).prod (r • ContinuousLinearMap.id ℝ E)
  have hL : HasFDerivAt (fun y : E => (r, r • y)) L x :=
    (hasFDerivAt_const _ _).prodMk (r • ContinuousLinearMap.id ℝ E).hasFDerivAt
  have h := ((hg.differentiable (by simp) (r, r • x)).hasFDerivAt.comp x hL).fderiv
  have he : L s.2 = r • ((0 : ℝ), s.2) := by simp [L]
  change fderiv ℝ (fun y => g (r, r • y)) x = _ at h
  simp only [logAdjoint, logAdjointParam, h, ContinuousLinearMap.comp_apply, he,
    map_smul, Complex.real_smul, Complex.ofReal_mul]
  ring

private theorem contDiff_foldAdjointParam (steps : List (ℝ × E))
    {g : ℝ × E → ℂ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (steps.foldr logAdjointParam g) := by
  induction steps with
  | nil => exact hg
  | cons s steps ih => exact contDiff_logAdjointParam s ih

private theorem foldAdjoint_rescale (steps : List (ℝ × E)) (r : ℝ) {g : ℝ × E → ℂ}
    (hg : ContDiff ℝ ∞ g) :
    steps.foldr logAdjoint (fun x => g (r, r • x)) =
      fun x => (steps.foldr logAdjointParam g) (r, r • x) := by
  induction steps with
  | nil => rfl
  | cons s steps ih =>
    rw [List.foldr_cons, List.foldr_cons, ih]
    exact logAdjoint_rescale s r (contDiff_foldAdjointParam steps hg)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem foldAdjointParam_zero (steps : List (ℝ × E))
    (g : ℝ × E → ℂ) (x : E) :
    steps.foldr logAdjointParam g (0, x) = g (0, x) := by
  induction steps with
  | nil => rfl
  | cons s steps ih => simpa only [List.foldr_cons, logAdjointParam_zero] using ih

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem foldAdjointParam_support (steps : List (ℝ × E))
    (g : ℝ × E → ℂ) {K : Set E} (hK : IsClosed K)
    (hg : ∀ q, q.2 ∉ K → g q = 0) :
    ∀ q, q.2 ∉ K → steps.foldr logAdjointParam g q = 0 := by
  induction steps with
  | nil => exact hg
  | cons s steps ih =>
    intro q hq
    exact logAdjointParam_eq_zero s _ hK ih hq

/-- All the operators can be transferred at once. The endpoint integrability hypotheses
suffice for the limit of compactly supported approximations to the constant test function. -/
theorem sdModel_integral_log_operators [HasContDiffBump E] (steps : List (ℝ × E))
    (f : E → ℂ) (hf : ContDiff ℝ ∞ f) (hI : Integrable f μ)
    (hEnd : Integrable (steps.foldl (fun g s => sdModelLogStep s g) f) μ) :
    (∫ x, steps.foldl (fun g s => sdModelLogStep s g) f x ∂μ) = ∫ x, f x ∂μ := by
  let B : ContDiffBump (0 : E) := ⟨1, 2, one_pos, by norm_num⟩
  let φ : E → ℂ := fun x => (B x : ℂ)
  let χ : ℝ × E → ℂ := φ ∘ Prod.snd
  let K := Metric.closedBall (0 : E) 2
  have hφ : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp B.contDiff
  have hφ0 : φ 0 = 1 := by
    change (B 0 : ℂ) = 1
    rw [B.one_of_mem_closedBall (by simp [B]), Complex.ofReal_one]
  have hφc : HasCompactSupport φ :=
    B.hasCompactSupport.comp_left Complex.ofReal_zero
  have hχ : ContDiff ℝ ∞ χ := hφ.comp contDiff_snd
  have hχc (q : ℝ × E) (hq : q.2 ∉ K) : χ q = 0 := by
    have hB : B q.2 = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      rwa [B.tsupport_eq]
    simp [χ, φ, hB]
  let T := steps.foldr logAdjointParam χ
  have hT : Continuous T := (contDiff_foldAdjointParam steps hχ).continuous
  have hT0 (x : E) : T (0, x) = φ x := foldAdjointParam_zero steps χ x
  have hTc (q : ℝ × E) (hq : q.2 ∉ K) : T q = 0 :=
    foldAdjointParam_support steps χ Metric.isClosed_closedBall hχc q hq
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨C, hC⟩ : BddAbove ((fun q => ‖T q‖) '' (Icc (0 : ℝ) 1 ×ˢ K)) :=
    ((isCompact_Icc.prod hK).image hT.norm).bddAbove
  have hbound (q : ℝ × E) (hq : q.1 ∈ Icc (0 : ℝ) 1) : ‖T q‖ ≤ max C 1 := by
    by_cases h : q.2 ∈ K
    · exact (hC ⟨q, ⟨hq, h⟩, rfl⟩).trans (le_max_left _ _)
    · rw [hTc _ h, norm_zero]
      exact zero_le_one.trans (le_max_right _ _)
  let r (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hRp (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hR (n : ℕ) : r n ∈ Icc (0 : ℝ) 1 := by
    refine ⟨(hRp n).le, ?_⟩
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hr0 : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  let f' := steps.foldl (fun g s => sdModelLogStep s g) f
  let L (n : ℕ) (x : E) := f' x * φ (r n • x)
  let R (n : ℕ) (x : E) := f x * T (r n, r n • x)
  have hEq (n : ℕ) : (∫ x, L n x ∂μ) = ∫ x, R n x ∂μ := by
    have hc : HasCompactSupport (fun x => φ (r n • x)) :=
      hφc.comp_homeomorph (Homeomorph.smul (isUnit_iff_ne_zero.mpr (hRp n).ne').unit)
    have hφ' : ContDiff ℝ ∞ (fun x => φ (r n • x)) :=
      hφ.comp (contDiff_const.smul contDiff_id)
    have he := integral_foldLogStep_mul steps hf hφ' hc (μ := μ)
    rw [← show (fun x => χ (r n, r n • x)) = (fun x => φ (r n • x)) from rfl,
      foldAdjoint_rescale steps (r n) hχ] at he
    exact he
  have hlim (x : E) : Tendsto (fun n => r n • x) atTop (𝓝 0) := by
    simpa only [zero_smul] using hr0.smul (tendsto_const_nhds (x := x))
  have hL : Tendsto (fun n => ∫ x, L n x ∂μ) atTop (𝓝 (∫ x, f' x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖f' x‖)
    · intro n
      exact hEnd.aestronglyMeasurable.mul
        (hφ.continuous.comp (continuous_const.smul continuous_id)).aestronglyMeasurable
    · exact hEnd.norm
    · intro n
      filter_upwards with x
      rw [show L n x = _ from rfl, norm_mul]
      have hB : ‖φ (r n • x)‖ ≤ 1 := by
        rw [show φ (r n • x) = (B (r n • x) : ℂ) from rfl, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (B.nonneg' _)]
        exact B.le_one
      exact mul_le_of_le_one_right (norm_nonneg _) hB
    · filter_upwards with x
      simpa only [L, hφ0, mul_one] using
        (tendsto_const_nhds.mul ((hφ.continuous.tendsto 0).comp (hlim x)) :
          Tendsto (fun n => f' x * φ (r n • x)) atTop (𝓝 (f' x * φ 0)))
  have hR' : Tendsto (fun n => ∫ x, R n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => max C 1 * ‖f x‖)
    · intro n
      have hc : Continuous (fun x : E => T (r n, r n • x)) :=
        hT.comp (continuous_const.prodMk (continuous_const.smul continuous_id))
      exact hI.aestronglyMeasurable.mul hc.aestronglyMeasurable
    · exact hI.norm.const_mul _
    · intro n
      filter_upwards with x
      rw [show R n x = _ from rfl, norm_mul, mul_comm ‖f x‖]
      exact mul_le_mul_of_nonneg_right (hbound _ (hR n)) (norm_nonneg _)
    · filter_upwards with x
      simpa only [R, hT0, hφ0, mul_one] using
        (tendsto_const_nhds.mul ((hT.tendsto (0, 0)).comp (hr0.prodMk_nhds (hlim x))) :
          Tendsto (fun n => f x * T (r n, r n • x)) atTop (𝓝 (f x * T (0, 0))))
  simp_rw [hEq] at hL
  exact tendsto_nhds_unique hL hR'

end QED.ChainProof.SetDModel
