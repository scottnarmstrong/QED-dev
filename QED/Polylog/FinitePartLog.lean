/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import QED.Polylog.FinitePart
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.MeasureTheory.Group.Integral

/-!
# Finite parts: uniqueness and calculus

With `x = exp s` the measure `dx / x` becomes Lebesgue measure on `ℝ`, scaling becomes translation
and inversion becomes reflection. The finite part in this coordinate is `HasFPR`; the statements
for `HasFP` follow.
-/

@[expose] public section

open MeasureTheory Set Polynomial Real Filter Topology

namespace QED.Polylog

variable {f g H K : ℝ → ℝ} {a b c : ℝ} {P Q : ℝ[X]}

/-! ### The logarithmic coordinate -/

theorem measurePreserving_exp_dlog : MeasurePreserving Real.exp volume dlogMeasure := by
  refine ⟨measurable_exp, Measure.ext fun s hs => ?_⟩
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := univ) (f := Real.exp)
    (f' := Real.exp) MeasurableSet.univ (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn (s.indicator fun x => ENNReal.ofReal x⁻¹)
  rw [image_univ, Real.range_exp, lintegral_indicator hs] at h
  rw [Measure.map_apply measurable_exp hs, dlogMeasure, withDensity_apply _ hs, h,
    setLIntegral_univ, ← lintegral_indicator_one (measurable_exp hs)]
  refine lintegral_congr fun x => ?_
  by_cases hx : Real.exp x ∈ s
  · rw [indicator_of_mem (by exact hx), indicator_of_mem hx, abs_of_pos (exp_pos x),
      ← ENNReal.ofReal_mul (exp_pos x).le, mul_inv_cancel₀ (exp_pos x).ne', ENNReal.ofReal_one,
      Pi.one_apply]
  · rw [indicator_of_notMem (by exact hx), indicator_of_notMem hx, mul_zero]

instance : SigmaFinite dlogMeasure := by
  unfold dlogMeasure
  infer_instance

theorem measurableEmbedding_exp : MeasurableEmbedding Real.exp :=
  Real.isOpenEmbedding_exp.measurableEmbedding

theorem integrable_dlog_iff : Integrable f dlogMeasure ↔ Integrable fun s => f (exp s) :=
  (measurePreserving_exp_dlog.integrable_comp_emb measurableEmbedding_exp).symm

theorem integral_dlog (f : ℝ → ℝ) : ∫ x, f x ∂dlogMeasure = ∫ s, f (exp s) :=
  (measurePreserving_exp_dlog.integral_comp measurableEmbedding_exp f).symm

theorem ae_dlog_iff {p : ℝ → Prop} : (∀ᵐ x ∂dlogMeasure, p x) ↔ ∀ᵐ s, p (exp s) := by
  rw [← measurePreserving_exp_dlog.map_eq, measurableEmbedding_exp.ae_map_iff]

theorem ae_dlog_pos : ∀ᵐ x ∂dlogMeasure, 0 < x := ae_dlog_iff.2 (.of_forall exp_pos)

/-- The integral against `dlogMeasure` is the integral of `f x / x` over `(0, ∞)`. -/
theorem integral_dlog_eq (f : ℝ → ℝ) : ∫ x, f x ∂dlogMeasure = ∫ x in Ioi 0, f x / x := by
  unfold dlogMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [ENNReal.toReal_ofReal (inv_nonneg.2 (le_of_lt hx)), smul_eq_mul]
  ring

/-- `logTail` in the logarithmic coordinate. -/
noncomputable def logTailR (P Q : ℝ[X]) (s : ℝ) : ℝ := if s < 0 then P.eval s else Q.eval s

theorem logTail_exp (P Q : ℝ[X]) (s : ℝ) : logTail P Q (exp s) = logTailR P Q s := by
  simp only [logTail, logTailR, exp_lt_one_iff, log_exp]

/-- The finite part in the logarithmic coordinate. -/
def HasFPR (H : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ P Q : ℝ[X], Integrable (fun s => H s - logTailR P Q s) ∧ ∫ s, (H s - logTailR P Q s) = c

theorem hasFP_iff : HasFP f c ↔ HasFPR (fun s => f (exp s)) c := by
  simp only [HasFP, HasFPR, integrable_dlog_iff, integral_dlog, logTail_exp]

theorem measurable_logTailR (P Q : ℝ[X]) : Measurable (logTailR P Q) :=
  Measurable.ite measurableSet_Iio P.continuous.measurable Q.continuous.measurable

theorem logTailR_add (P Q P' Q' : ℝ[X]) (s : ℝ) :
    logTailR (P + P') (Q + Q') s = logTailR P Q s + logTailR P' Q' s := by
  unfold logTailR; split_ifs <;> simp

theorem logTailR_mul (P Q P' Q' : ℝ[X]) (s : ℝ) :
    logTailR (P * P') (Q * Q') s = logTailR P Q s * logTailR P' Q' s := by
  unfold logTailR; split_ifs <;> simp

theorem logTailR_sub (P Q P' Q' : ℝ[X]) (s : ℝ) :
    logTailR (P - P') (Q - Q') s = logTailR P Q s - logTailR P' Q' s := by
  unfold logTailR; split_ifs <;> simp

theorem logTailR_C_mul (q : ℝ) (P Q : ℝ[X]) (s : ℝ) :
    logTailR (C q * P) (C q * Q) s = q * logTailR P Q s := by
  unfold logTailR; split_ifs <;> simp

/-! ### Uniqueness -/

private theorem fp_poly_eq_zero {l : Filter ℝ} (hl : l = atTop ∨ l = atBot) {S : Set ℝ}
    (hS : S ∈ l) (h : IntegrableOn (fun s => P.eval s) S) : P = 0 := by
  by_contra hP
  obtain ⟨δ, hδ, he⟩ : ∃ δ > 0, ∀ᶠ s in l, δ ≤ |P.eval s| := by
    by_cases hd : 0 < P.degree
    · refine ⟨1, one_pos, ?_⟩
      rcases hl with rfl | rfl
      · exact (P.abs_tendsto_atTop hd).eventually_ge_atTop 1
      · exact (P.abs_tendsto_atBot hd).eventually_ge_atTop 1
    · have h0 := eq_C_of_degree_le_zero (not_lt.1 hd)
      refine ⟨|P.coeff 0|, abs_pos.2 fun h1 => hP (by rw [h0, h1, C_0]), .of_forall fun s => ?_⟩
      conv_rhs => rw [h0, eval_C]
  have key {T : Set ℝ} (hT : MeasurableSet T) (hv : volume T = ⊤) (hTS : T ⊆ S)
      (hTd : ∀ s ∈ T, δ ≤ |P.eval s|) : False := by
    have h1 : IntegrableOn (fun _ : ℝ => δ) T := by
      refine Integrable.mono' (h.mono_set hTS).norm aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem hT] with s hs
      rw [Real.norm_of_nonneg hδ.le]
      exact hTd s hs
    rw [integrableOn_const_iff] at h1
    rcases h1 with h1 | h1
    · exact hδ.ne' (by simpa using h1)
    · exact h1.ne hv
  rcases hl with rfl | rfl
  · obtain ⟨A, hA⟩ := mem_atTop_sets.1 (inter_mem hS he)
    exact key measurableSet_Ici Real.volume_Ici (fun s hs => (hA s hs).1) fun s hs => (hA s hs).2
  · obtain ⟨A, hA⟩ := mem_atBot_sets.1 (inter_mem hS he)
    exact key measurableSet_Iic Real.volume_Iic (fun s hs => (hA s hs).1) fun s hs => (hA s hs).2

/-- An integrable logarithmic tail is zero. -/
theorem logTailR_eq_zero (h : Integrable (logTailR P Q)) : P = 0 ∧ Q = 0 := by
  constructor
  · refine fp_poly_eq_zero (.inr rfl) (Iio_mem_atBot 0) ?_
    exact h.integrableOn.congr_fun (fun s hs => ite_eq_left hs) measurableSet_Iio
  · refine fp_poly_eq_zero (.inl rfl) (Ici_mem_atTop 0) ?_
    exact h.integrableOn.congr_fun (fun s hs => ite_eq_right (not_lt.2 hs)) measurableSet_Ici

/-- The polynomials and the value do not depend on the choice of the decomposition. -/
theorem HasFPR.unique (h : HasFPR H a) (h' : HasFPR H b) : a = b := by
  obtain ⟨P, Q, hi, rfl⟩ := h
  obtain ⟨P', Q', hi', rfl⟩ := h'
  have h0 := logTailR_eq_zero (P := P' - P) (Q := Q' - Q) <| (hi.sub hi').congr <|
    .of_forall fun s => by simp only [Pi.sub_apply, logTailR_sub]; ring
  rw [sub_eq_zero.1 h0.1, sub_eq_zero.1 h0.2]

theorem HasFP.unique (h : HasFP f a) (h' : HasFP f b) : a = b :=
  (hasFP_iff.1 h).unique (hasFP_iff.1 h')

theorem HasFP.fpable (h : HasFP f c) : FPable f := ⟨c, h⟩

theorem FPable.hasFP (h : FPable f) : HasFP f (FP f) := by
  rw [FP, dite_eq_left h]
  exact h.choose_spec

theorem HasFP.fp_eq (h : HasFP f c) : FP f = c := h.fpable.hasFP.unique h

/-! ### Linearity, integrable functions, tails -/

theorem HasFPR.congr_ae (h : HasFPR H c) (e : H =ᵐ[volume] K) : HasFPR K c := by
  obtain ⟨P, Q, hi, rfl⟩ := h
  have e' : (fun s => H s - logTailR P Q s) =ᵐ[volume] fun s => K s - logTailR P Q s :=
    e.mono fun s hs => by simp only [hs]
  exact ⟨P, Q, hi.congr e', (integral_congr_ae e').symm⟩

theorem HasFPR.add (h : HasFPR H a) (h' : HasFPR K b) : HasFPR (fun s => H s + K s) (a + b) := by
  obtain ⟨P, Q, hi, rfl⟩ := h
  obtain ⟨P', Q', hi', rfl⟩ := h'
  have e : (fun s => H s + K s - logTailR (P + P') (Q + Q') s) =
      fun s => (H s - logTailR P Q s) + (K s - logTailR P' Q' s) := by
    funext s; rw [logTailR_add]; ring
  exact ⟨P + P', Q + Q', by rw [e]; exact hi.add hi', by rw [e, integral_add hi hi']⟩

theorem HasFPR.const_mul (h : HasFPR H a) (q : ℝ) : HasFPR (fun s => q * H s) (q * a) := by
  obtain ⟨P, Q, hi, rfl⟩ := h
  have e : (fun s => q * H s - logTailR (C q * P) (C q * Q) s) =
      fun s => q * (H s - logTailR P Q s) := by
    funext s; rw [logTailR_C_mul]; ring
  exact ⟨C q * P, C q * Q, by rw [e]; exact hi.const_mul q, by rw [e, integral_const_mul]⟩

theorem hasFPR_of_integrable (h : Integrable H) : HasFPR H (∫ s, H s) := by
  have e : (fun s => H s - logTailR 0 0 s) = H := by funext s; simp [logTailR]
  exact ⟨0, 0, by rwa [e], by rw [e]⟩

theorem hasFPR_logTailR (P Q : ℝ[X]) : HasFPR (logTailR P Q) 0 :=
  ⟨P, Q, by simp, by simp⟩

theorem HasFP.congr_ae (h : HasFP f c) (e : f =ᵐ[dlogMeasure] g) : HasFP g c :=
  hasFP_iff.2 ((hasFP_iff.1 h).congr_ae (ae_dlog_iff.1 e))

theorem HasFP.congr (h : HasFP f c) (e : ∀ x, 0 < x → f x = g x) : HasFP g c :=
  h.congr_ae (ae_dlog_pos.mono e)

theorem HasFP.add (h : HasFP f a) (h' : HasFP g b) : HasFP (fun x => f x + g x) (a + b) :=
  hasFP_iff.2 ((hasFP_iff.1 h).add (hasFP_iff.1 h'))

theorem HasFP.const_mul (h : HasFP f a) (q : ℝ) : HasFP (fun x => q * f x) (q * a) :=
  hasFP_iff.2 ((hasFP_iff.1 h).const_mul q)

theorem HasFP.sub (h : HasFP f a) (h' : HasFP g b) : HasFP (fun x => f x - g x) (a - b) := by
  have := h.add (h'.const_mul (-1))
  rw [show a - b = a + -1 * b by ring]
  exact this.congr fun x _ => by ring

/-- The finite part of an integrable function is its integral. -/
theorem hasFP_of_integrable (h : Integrable f dlogMeasure) : HasFP f (∫ x, f x ∂dlogMeasure) := by
  rw [integral_dlog]
  exact hasFP_iff.2 (hasFPR_of_integrable (integrable_dlog_iff.1 h))

/-- The finite part of a logarithmic polynomial on `(0, 1)` and of another one on `[1, ∞)`
is zero. -/
theorem hasFP_logTail (P Q : ℝ[X]) : HasFP (logTail P Q) 0 :=
  hasFP_iff.2 (by simpa only [logTail_exp] using hasFPR_logTailR P Q)

theorem hasFP_zero : HasFP (fun _ => 0) 0 := by
  simpa using hasFP_of_integrable (f := fun _ => 0) (integrable_zero ℝ ℝ dlogMeasure)

theorem hasFP_log_pow_Iio (j : ℕ) : HasFP (fun x => if x < 1 then log x ^ j else 0) 0 :=
  (hasFP_logTail (X ^ j) 0).congr fun x _ => by simp [logTail]

theorem hasFP_log_pow_Ioi (j : ℕ) : HasFP (fun x => if 1 < x then log x ^ j else 0) 0 := by
  refine (hasFP_logTail 0 (X ^ j)).congr_ae ?_
  have h1 : ∀ᵐ x ∂dlogMeasure, x ≠ 1 :=
    ae_dlog_iff.2 ((Measure.ae_ne volume (0 : ℝ)).mono fun s hs => by simpa using hs)
  filter_upwards [h1] with x hx
  rcases lt_or_gt_of_ne hx with h | h
  · simp [logTail, h, h.le]
  · simp [logTail, h, h.le]

theorem hasFP_list_sum {β : Type*} (L : List β) {F : β → ℝ → ℝ} {A : β → ℝ}
    (h : ∀ q ∈ L, HasFP (F q) (A q)) :
    HasFP (fun x => (L.map fun q => F q x).sum) (L.map A).sum := by
  induction L with
  | nil => simpa using hasFP_zero
  | cons q L ih =>
    simpa only [List.map_cons, List.sum_cons] using
      (h q (by simp)).add (ih fun r hr => h r (by simp [hr]))

theorem hasFP_finset_sum {β : Type*} (S : Finset β) {F : β → ℝ → ℝ} {A : β → ℝ}
    (h : ∀ q ∈ S, HasFP (F q) (A q)) :
    HasFP (fun x => ∑ q ∈ S, F q x) (∑ q ∈ S, A q) := by
  simpa only [Finset.sum_map_toList] using
    hasFP_list_sum S.toList fun q hq => h q (Finset.mem_toList.1 hq)

/-! ### Inversion and scaling -/

theorem HasFPR.comp_neg (h : HasFPR H c) : HasFPR (fun s => H (-s)) c := by
  obtain ⟨P, Q, hi, rfl⟩ := h
  have e : (fun s => H (-s) - logTailR (Q.comp (-X)) (P.comp (-X)) s) =ᵐ[volume]
      fun s => H (-s) - logTailR P Q (-s) := by
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with s hs
    rcases lt_or_gt_of_ne hs with h | h
    · simp [logTailR, h, h.le]
    · simp [logTailR, h, h.le]
  refine ⟨_, _, hi.comp_neg.congr e.symm, ?_⟩
  rw [integral_congr_ae e, integral_neg_eq_self (fun s => H s - logTailR P Q s)]

/-- The finite part is invariant under `x ↦ 1 / x`. -/
theorem HasFP.comp_inv (h : HasFP f c) : HasFP (fun x => f x⁻¹) c :=
  hasFP_iff.2 (by simpa only [exp_neg] using (hasFP_iff.1 h).comp_neg)

/-- A translated tail differs from a tail by a function with compact support. -/
theorem logTailR_translate (P Q : ℝ[X]) (a : ℝ) :
    Integrable (fun s => logTailR P Q (s + a) - logTailR (P.comp (X + C a)) (Q.comp (X + C a)) s) ∧
    ∫ s, (logTailR P Q (s + a) - logTailR (P.comp (X + C a)) (Q.comp (X + C a)) s) =
      ∫ u in (0)..a, (Q - P).eval u := by
  have hc : Continuous fun s => (Q - P).eval (s + a) := (Q - P).continuous.comp (continuous_add_const a)
  rcases le_total 0 a with ha | ha
  · have e : (fun s => logTailR P Q (s + a) -
        logTailR (P.comp (X + C a)) (Q.comp (X + C a)) s) =
        (Ico (-a) 0).indicator fun s => (Q - P).eval (s + a) := by
      funext s
      by_cases h1 : s < 0 <;> by_cases h2 : s + a < 0
      · rw [indicator_of_notMem (fun h => by linarith [h.1])]; simp [logTailR, h1, h2]
      · rw [indicator_of_mem (mem_Ico.2 ⟨by linarith, h1⟩)]; simp [logTailR, h1, h2]
      · linarith
      · rw [indicator_of_notMem (fun h => h1 h.2)]; simp [logTailR, h1, h2]
    rw [e, integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_add_right (fun u => (Q - P).eval u)]
    refine ⟨(integrable_indicator_iff measurableSet_Ico).2
      ((hc.integrableOn_Icc).mono_set Ico_subset_Icc_self), by simp⟩
  · have e : (fun s => logTailR P Q (s + a) -
        logTailR (P.comp (X + C a)) (Q.comp (X + C a)) s) =
        (Ico 0 (-a)).indicator fun s => -(Q - P).eval (s + a) := by
      funext s
      by_cases h1 : s < 0 <;> by_cases h2 : s + a < 0
      · rw [indicator_of_notMem (fun h => by linarith [h.1])]; simp [logTailR, h1, h2]
      · linarith
      · rw [indicator_of_mem (mem_Ico.2 ⟨by linarith, by linarith⟩)]; simp [logTailR, h1, h2]
      · rw [indicator_of_notMem (fun h => by linarith [h.2])]; simp [logTailR, h1, h2]
    rw [e, integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_add_right (fun u => (Q - P).eval u),
      ← intervalIntegral.integral_symm]
    refine ⟨(integrable_indicator_iff measurableSet_Ico).2
      ((hc.neg.integrableOn_Icc).mono_set Ico_subset_Icc_self), by simp⟩

/-- Translation adds `∫₀ᵃ (Q - P)` to the finite part, a polynomial in `a`. -/
theorem hasFPR_translate (hi : Integrable fun s => H s - logTailR P Q s) (a : ℝ) :
    HasFPR (fun s => H (s + a))
      ((∫ s, (H s - logTailR P Q s)) + ∫ u in (0)..a, (Q - P).eval u) := by
  have h1 := hi.comp_add_right a
  obtain ⟨h2, h3⟩ := logTailR_translate P Q a
  refine ⟨P.comp (X + C a), Q.comp (X + C a), (h1.add h2).congr (.of_forall fun s => ?_), ?_⟩
  · simp only [Pi.add_apply]; ring
  · rw [← h3, ← integral_add_right_eq_self (fun s => H s - logTailR P Q s) a,
      ← integral_add h1 h2]
    congr 1 with s
    ring

/-- Scaling `x ↦ c x` adds a polynomial in `log c` to the finite part, namely
`∫₀^{log c} (Q - P)`, where `P` and `Q` are the logarithmic polynomials of `f` at `0` and `∞`. -/
theorem hasFP_comp_mul (hi : Integrable (fun x => f x - logTail P Q x) dlogMeasure)
    (hc : 0 < c) : HasFP (fun x => f (c * x))
      (FP f + ∫ u in (0)..log c, (Q - P).eval u) := by
  have hF : HasFP f (∫ x, (f x - logTail P Q x) ∂dlogMeasure) := ⟨P, Q, hi, rfl⟩
  rw [hF.fp_eq, integral_dlog]
  rw [integrable_dlog_iff] at hi
  simp only [logTail_exp] at hi ⊢
  refine hasFP_iff.2 ?_
  have h := hasFPR_translate (H := fun s => f (exp s)) hi (log c)
  simpa only [exp_add, exp_log hc, mul_comm] using h

end QED.Polylog
