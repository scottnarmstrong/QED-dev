/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1H8Sym
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.Polynomial

/-!
# Integrable singularities at the roots

`H8Weak r ψ`: near `r` the function `ψ` is smaller than `1 / |u - r|` by more than every power of
the logarithm.

* `H8Weak.integrableAt`: then `ψ` is integrable near `r`.
* `H8Weak.limit`: then a primitive that is symmetric at `r` has a limit at `r`.
* `h8_fpable`, `h8_fpable_pvCut`: finite parts from local integrability.
-/

@[expose] public section

open MeasureTheory Set Filter Real Topology QED.Polylog Polynomial Asymptotics

namespace QED.ThreeLoopE

variable {f g G ψ : ℝ → ℝ} {P : ℝ[X]} {a r : ℝ}

/-- `ε ψ (r ± ε)` is smaller than every power of `1 / log ε`. -/
def H8Weak (r : ℝ) (ψ : ℝ → ℝ) : Prop :=
  I4OuterLogExpansion (𝓝[>] 0) (fun ε => ε * ψ (r + ε)) 0 ∧
    I4OuterLogExpansion (𝓝[>] 0) (fun ε => ε * ψ (r - ε)) 0

theorem H8Weak.add (hf : H8Weak r f) (hg : H8Weak r g) : H8Weak r fun u => f u + g u := by
  constructor
  · simpa [mul_add] using i4_outer_log_expansion_add hf.1 hg.1
  · simpa [mul_add] using i4_outer_log_expansion_add hf.2 hg.2

/-- A symmetric function is weak. -/
theorem H8Sym.weak (h : H8Sym r f) : H8Weak r f := by
  obtain ⟨P, h1, h2⟩ := h
  have h0 : I4OuterLogExpansion (𝓝[>] 0) (fun ε : ℝ => ε) 0 := by
    simpa using i4_outer_log_expansion_of_differentiable (F := fun ε : ℝ => ε) (by fun_prop)
  exact ⟨by simpa using i4_outer_log_expansion_mul h0 h1,
    by simpa using i4_outer_log_expansion_mul h0 h2⟩

/-- A polynomial in the logarithm that tends to `0` is `0`. -/
theorem h8_poly_zero (hP : I4OuterLogExpansion (𝓝[>] 0) f P) (h : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    P = 0 := by
  have h1 : Tendsto (fun x => P.eval (log x)) (𝓝[>] 0) (𝓝 0) := by
    have h2 := h.sub (hP 0)
    simp only [pow_zero, mul_one, sub_sub_cancel, sub_zero] at h2
    exact h2
  have h2 : Tendsto (fun T => (P.comp (-X)).eval T) atTop (𝓝 0) := by
    refine ((h1.comp tendsto_exp_atBot_nhdsGT).comp tendsto_neg_atTop_atBot).congr fun T => ?_
    simp [eval_comp]
  have h3 : P.comp (-X) = 0 := leadingCoeff_eq_zero.1 ((Polynomial.tendsto_nhds_iff _).1 h2).1
  simpa [comp_assoc] using congrArg (fun Q => Q.comp (-X)) h3

/-- `ε ↦ r + σ ε` stays away from `r`. -/
theorem h8_side {σ : ℝ} (hσ : σ ≠ 0) (r : ℝ) :
    Tendsto (fun ε => r + σ * ε) (𝓝[>] 0) (𝓝[≠] r) := by
  refine tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun ε => r + σ * ε).tendsto' 0 r
    (by simp)).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε h
  exact mul_ne_zero hσ (ne_of_gt hε) (by simpa using h)

/-- A symmetric function that tends to `0` at `r`, divided by `u - r`, is weak. -/
theorem H8Sym.div_weak (h : H8Sym r f) (h0 : Tendsto f (𝓝[≠] r) (𝓝 0)) :
    H8Weak r fun u => (u - r)⁻¹ * f u := by
  obtain ⟨P, h1, h2⟩ := h
  have hP : P = 0 := h8_poly_zero h1 (by
    simpa [Function.comp_def] using h0.comp (h8_side one_ne_zero r))
  subst hP
  constructor
  · refine i4_outer_log_expansion_congr h1 ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have : ε ≠ 0 := ne_of_gt hε
    rw [add_sub_cancel_left, mul_inv_cancel_left₀ this]
  · refine i4_outer_log_expansion_congr (by simpa using i4_outer_log_expansion_mul_const h2 (-1)) ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have : ε ≠ 0 := ne_of_gt hε
    rw [show r - ε - r = -ε by ring]
    field_simp

theorem H8Weak.mul_sym (hf : H8Weak r f) (hg : H8Sym r g) : H8Weak r fun u => f u * g u := by
  obtain ⟨P, h1, h2⟩ := hg
  constructor
  · simpa [mul_assoc] using i4_outer_log_expansion_mul hf.1 h1
  · simpa [mul_assoc] using i4_outer_log_expansion_mul hf.2 h2

theorem H8Weak.congr (hf : H8Weak r f) (e : f =ᶠ[𝓝[≠] r] g) : H8Weak r g := by
  constructor
  · refine i4_outer_log_expansion_congr hf.1 ?_
    have h := (h8_side one_ne_zero r).eventually e
    filter_upwards [h] with ε h
    rw [one_mul] at h
    rw [h]
  · refine i4_outer_log_expansion_congr hf.2 ?_
    have h := (h8_side (neg_ne_zero.2 one_ne_zero) r).eventually e
    filter_upwards [h] with ε h
    rw [neg_one_mul, ← sub_eq_add_neg] at h
    rw [h]

/-! ### Integrability -/

/-- `1 / (x log² x)` is integrable at `0`. -/
theorem h8_int_log : IntervalIntegrable (fun x => (x * log x ^ 2)⁻¹) volume 0 (1 / 2) := by
  refine intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := fun x => -(log x)⁻¹) ?_ ?_ ?_
  · rw [uIcc_of_le (by norm_num)]
    intro x hx
    rcases hx.1.eq_or_lt with rfl | h0
    · have : Tendsto (fun x => -(log x)⁻¹) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_log_nhdsGT_zero.inv_tendsto_atBot).neg
      have h2 : ContinuousWithinAt (fun x => -(log x)⁻¹) (Ioi 0) 0 := by
        simpa [ContinuousWithinAt] using this
      exact (continuousWithinAt_insert_self.2 h2).mono fun y hy =>
        hy.1.eq_or_lt.imp (·.symm) id
    · have : log x ≠ 0 := (log_neg h0 (by linarith [hx.2])).ne
      exact ((continuousAt_log h0.ne').inv₀ this).neg.continuousWithinAt
  · intro x hx
    rw [min_eq_left (by norm_num), max_eq_right (by norm_num)] at hx
    have : log x ≠ 0 := (log_neg hx.1 (by linarith [hx.2])).ne
    refine ((hasDerivAt_log hx.1.ne').inv this).neg.congr_deriv ?_
    have := hx.1.ne'
    field_simp
  · intro x hx
    rw [min_eq_left (by norm_num), max_eq_right (by norm_num)] at hx
    have := hx.1
    positivity

theorem h8_half {F : ℝ → ℝ} (h : I4OuterLogExpansion (𝓝[>] 0) (fun ε => ε * F ε) 0)
    (hm : AEStronglyMeasurable F volume) : ∃ δ > 0, IntegrableOn F (Ioo 0 δ) := by
  have h1 := (h 2).abs.eventually_le_const (show |(0 : ℝ)| < 1 by simp)
  obtain ⟨δ, hδ, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), ?_⟩
  have h3 := h8_int_log
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)] at h3
  refine Integrable.mono' (h3.mono_set (Ioo_subset_Ioo_right (min_le_right _ _))) hm.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have h4 := h2 ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
  have hx0 : 0 < x := hx.1
  have hl : log x ≠ 0 := (log_neg hx0 (by linarith [hx.2.trans_le (min_le_right _ _)])).ne
  simp only [mem_ofPred_eq, eval_zero, sub_zero, abs_mul, abs_of_pos hx0, abs_pow, sq_abs] at h4
  have h5 : 0 < x * log x ^ 2 := by positivity
  rw [norm_eq_abs, ← one_div, le_div_iff₀ h5]
  linarith

/-- **A weak singularity is integrable.** -/
theorem H8Weak.integrableAt (h : H8Weak r ψ) (hm : AEStronglyMeasurable ψ volume) :
    IntegrableAtFilter ψ (𝓝 r) := by
  obtain ⟨δ, hδ, h1⟩ := h8_half h.1
    (hm.comp_measurePreserving (measurePreserving_add_left volume r))
  obtain ⟨η, hη, h2⟩ := h8_half h.2
    (hm.comp_measurePreserving (Measure.measurePreserving_sub_left volume r))
  have h3 : IntegrableOn ψ (Ioo r (r + δ)) := by
    have := (measurePreserving_add_left volume r).integrableOn_comp_preimage
      (MeasurableEquiv.addLeft r).measurableEmbedding (f := ψ) (s := Ioo r (r + δ))
    refine this.1 ?_
    simpa [Function.comp_def] using h1
  have h4 : IntegrableOn ψ (Ioo (r - η) r) := by
    have := (Measure.measurePreserving_sub_left volume r).integrableOn_comp_preimage
      (MeasurableEquiv.subLeft r).measurableEmbedding (f := ψ) (s := Ioo (r - η) r)
    refine this.1 ?_
    simpa [Function.comp_def] using h2
  refine ⟨Ioo (r - η) (r + δ), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
  have h5 : IntegrableOn ψ (Ioo (r - η) r ∪ {r} ∪ Ioo r (r + δ)) :=
    (h4.union (by simp)).union h3
  refine h5.mono_set fun x hx => ?_
  rcases lt_trichotomy x r with h | h | h
  · exact .inl (.inl ⟨hx.1, h⟩)
  · exact .inl (.inr h)
  · exact .inr ⟨h, hx.2⟩

/-! ### The limit of a primitive -/

/-- **A symmetric primitive of a weak singularity has a limit.** -/
theorem H8Weak.limit (h : H8Weak r ψ) (hG : H8Sym r G)
    (hd : ∀ᶠ u in 𝓝[≠] r, HasDerivAt G (ψ u) u) : ∃ ℓ, Tendsto G (𝓝[≠] r) (𝓝 ℓ) := by
  obtain ⟨P, h1, h2⟩ := hG
  have hP : derivative P = 0 := by
    refine h8_poly_deriv h1 h.1 ?_
    have ht := h8_side one_ne_zero r
    simp only [one_mul] at ht
    filter_upwards [ht.eventually hd, self_mem_nhdsWithin] with ε h3 h4
    have : ε ≠ 0 := ne_of_gt h4
    refine (h3.comp_const_add r ε).congr_deriv ?_
    field_simp
  have e := eq_C_of_derivative_eq_zero hP
  refine ⟨P.coeff 0, ?_⟩
  rw [e] at h1 h2
  have t1 : Tendsto (fun ε => G (r + ε)) (𝓝[>] 0) (𝓝 (P.coeff 0)) := by
    simpa using (h1 0).add_const (P.coeff 0)
  have t2 : Tendsto (fun ε => G (r - ε)) (𝓝[>] 0) (𝓝 (P.coeff 0)) := by
    simpa using (h2 0).add_const (P.coeff 0)
  rw [← Iio_union_Ioi, nhdsWithin_union, tendsto_sup]
  constructor
  · have ht : Tendsto (fun u => r - u) (𝓝[<] r) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun u => r - u).tendsto' r 0
        (by simp)).mono_left nhdsWithin_le_nhds, by
          filter_upwards [self_mem_nhdsWithin] with u hu using sub_pos.2 hu⟩
    simpa [Function.comp_def] using t2.comp ht
  · have ht : Tendsto (fun u => u - r) (𝓝[>] r) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun u => u - r).tendsto' r 0
        (by simp)).mono_left nhdsWithin_le_nhds, by
          filter_upwards [self_mem_nhdsWithin] with u hu using sub_pos.2 hu⟩
    simpa [Function.comp_def] using t1.comp ht

/-! ### Finite parts -/

/-- Integrability in the coordinate `log u`. -/
theorem h8_integrableAt_exp {s : ℝ} (h : IntegrableAtFilter f (𝓝 (exp s)))
    (hm : AEStronglyMeasurable (fun s => f (exp s)) volume) :
    IntegrableAtFilter (fun s => f (exp s)) (𝓝 s) := by
  obtain ⟨T, hT, hi⟩ := h
  obtain ⟨δ, hδ, h1⟩ := Metric.mem_nhds_iff.1 (continuous_exp.continuousAt.preimage_mem_nhds hT)
  rw [Real.ball_eq_Ioo] at h1
  refine ⟨Ioo (s - δ) (s + δ), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
  have h2 := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) (exp_injective.injOn) f).1
      (hi.mono_set (image_subset_iff.2 h1))
  refine Integrable.mono' (h2.norm.const_mul (exp (-(s - δ)))) hm.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [norm_smul, norm_eq_abs (|exp x|), abs_abs, abs_of_pos (exp_pos x), ← mul_assoc, ← exp_add]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_exp (by linarith [hx.1]))

/-- Expansions in `log` at both ends and local integrability give a finite part. -/
theorem h8_fpable {c₀ c₁ : ℝ} (hm : AEStronglyMeasurable (fun s => f (exp s)) volume)
    (hl : ∀ u > 0, IntegrableAtFilter f (𝓝 u))
    (h0 : MwordReg (𝓝[>] 0) f c₀) (h1 : MwordReg atTop f c₁) : FPable f := by
  obtain ⟨P, -, hP⟩ := h0
  obtain ⟨Q, -, hQ⟩ := h1
  refine (hasFP_iff.2 ⟨P, Q, ?_, rfl⟩).fpable
  have hT : AEStronglyMeasurable (logTailR P Q) volume :=
    (measurable_logTailR P Q).aestronglyMeasurable
  have key {l : Filter ℝ} {F : ℝ → ℝ} (h : Tendsto (fun s => F s * s ^ 2) l (𝓝 0))
      (h' : ∀ᶠ s in l, 1 ≤ s ^ 2) : F =O[l] fun s => (1 + s ^ 2)⁻¹ := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [h.abs.eventually_le_const (show |(0 : ℝ)| < 1 by simp), h'] with s h1 h2
    have h3 : 0 < 1 + s ^ 2 := by positivity
    rw [norm_eq_abs, Real.norm_of_nonneg (inv_nonneg.2 h3.le), ← div_eq_mul_inv, le_div_iff₀ h3]
    rw [abs_mul, abs_of_nonneg (sq_nonneg s)] at h1
    nlinarith [abs_nonneg (F s)]
  have hg (l : Filter ℝ) : IntegrableAtFilter (fun s : ℝ => (1 + s ^ 2)⁻¹) l :=
    integrable_inv_one_add_sq.integrableAtFilter l
  refine LocallyIntegrable.integrable_of_isBigO_atBot_atTop (fun s => ?_)
    (key ?_ ?_) (hg _) (key ?_ ?_) (hg _)
  · refine (h8_integrableAt_exp (hl _ (exp_pos s)) hm).sub ?_
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := s - 1) (b := s + 1)).exists_bound_of_continuousOn
      (f := fun s => |P.eval s| + |Q.eval s|)
      (P.continuous.abs.add Q.continuous.abs).continuousOn
    refine ⟨Icc (s - 1) (s + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
    refine Integrable.mono' (g := fun _ => B) (integrable_const B) hT.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    refine le_trans ?_ ((le_abs_self _).trans (hB x hx))
    rw [logTailR, Real.norm_eq_abs]
    split_ifs
    · linarith [abs_nonneg (Q.eval x)]
    · linarith [abs_nonneg (P.eval x)]
  · refine ((hP 2).comp tendsto_exp_atBot_nhdsGT).congr' ?_
    filter_upwards [eventually_lt_atBot 0] with s hs
    simp [logTailR, hs]
  · filter_upwards [eventually_le_atBot (-1)] with s hs
    nlinarith
  · refine ((hQ 2).comp tendsto_exp_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with s hs
    simp [logTailR, not_lt.2 hs]
  · filter_upwards [eventually_ge_atTop 1] with s hs
    nlinarith

theorem h8_fpable_pvCut {c₀ c₁ ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (hm : AEStronglyMeasurable (fun s => f (exp s)) volume)
    (hl : ∀ u > 0, u ≠ a → IntegrableAtFilter f (𝓝 u))
    (h0 : MwordReg (𝓝[>] 0) f c₀) (h1 : MwordReg atTop f c₁) : FPable (pvCut a ε f) := by
  have hS : MeasurableSet {u : ℝ | |log (u / a)| ≤ ε} :=
    measurableSet_le (by fun_prop) measurable_const
  have e : pvCut a ε f = {u : ℝ | |log (u / a)| ≤ ε}ᶜ.indicator f := by
    funext u
    by_cases h : |log (u / a)| ≤ ε <;> simp [pvCut, h]
  refine h8_fpable ?_ (fun u hu => ?_) (h0.congr (pvCut_zero ha ε f).symm)
    (h1.congr (pvCut_atTop ha ε f).symm)
  · rw [e]
    exact hm.indicator (hS.compl.preimage measurable_exp)
  by_cases hua : u = a
  · subst hua
    have hc : ContinuousAt (fun x => |log (x / u)|) u :=
      ((continuousAt_id.div_const u).log (div_pos hu hu).ne').abs
    refine ⟨{x | |log (x / u)| < ε}, hc.eventually_lt_const (by simpa [hu.ne'] using hε), ?_⟩
    refine (integrableOn_zero (μ := volume)).congr_fun (fun x hx => ?_)
      (measurableSet_lt (by fun_prop) measurable_const)
    exact (ite_eq_left (le_of_lt hx)).symm
  · obtain ⟨T, hT, hi⟩ := hl u hu hua
    exact ⟨T, hT, by rw [e]; exact hi.indicator hS.compl⟩

end QED.ThreeLoopE

end
