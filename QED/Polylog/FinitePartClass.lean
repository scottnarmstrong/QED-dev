/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.FinitePartLog
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Polynomial

/-!
# Class E: closure properties

In the coordinate `x = exp s` a function of class E is a logarithmic tail up to an error
`C exp (-η |s|)` (`classE_iff`). The class is closed under sums, products, cuts at `1` and
inversion; its functions have finite parts, also after multiplication by powers of `log x`.
-/

@[expose] public section

open MeasureTheory Set Polynomial Real Filter Topology

namespace QED.Polylog

variable {f g H K : ℝ → ℝ}

/-- Class E in the logarithmic coordinate. -/
def ClassER (H : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable H volume ∧ ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, ∃ P Q : ℝ[X],
    ∀ s, |H s - logTailR P Q s| ≤ C * exp (-(η * |s|))

theorem aestronglyMeasurable_dlog_iff :
    AEStronglyMeasurable f dlogMeasure ↔ AEStronglyMeasurable (fun s => f (exp s)) volume := by
  rw [← measurePreserving_exp_dlog.map_eq, measurableEmbedding_exp.aestronglyMeasurable_map_iff]
  rfl

theorem _root_.ContinuousOn.aestronglyMeasurable_dlog (h : ContinuousOn f (Ioi 0)) :
    AEStronglyMeasurable f dlogMeasure :=
  aestronglyMeasurable_dlog_iff.2
    (h.comp_continuous continuous_exp fun s => exp_pos s).aestronglyMeasurable

/-- The value at one point does not matter. -/
theorem ClassER.congr (h : ClassER H) (e : ∀ s, s ≠ 0 → H s = K s) : ClassER K := by
  obtain ⟨hm, η, hη, C, P, Q, hb⟩ := h
  refine ⟨hm.congr ((Measure.ae_ne volume (0 : ℝ)).mono e), η, hη,
    max C |K 0 - logTailR P Q 0|, P, Q, fun s => ?_⟩
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · rw [← e s hs]
    exact (hb s).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)

theorem classE_iff : ClassE f ↔ ClassER fun s => f (exp s) := by
  have hr (s η : ℝ) : exp s ^ η = exp (η * s) := by rw [← exp_mul, mul_comm]
  constructor
  · rintro ⟨hm, η, hη, C, P, Q, h0, h1⟩
    refine ⟨aestronglyMeasurable_dlog_iff.1 hm, η, hη, C, P, Q, fun s => ?_⟩
    rcases lt_or_ge s 0 with hs | hs
    · rw [logTailR, ite_eq_left hs]
      have := h0 (exp s) (exp_pos s) (exp_le_one_iff.2 hs.le)
      rwa [log_exp, hr, show η * s = -(η * |s|) by rw [abs_of_neg hs]; ring] at this
    · rw [logTailR, ite_eq_right (not_lt.2 hs)]
      have := h1 (exp s) (one_le_exp_iff.2 hs)
      rwa [log_exp, hr, show -η * s = -(η * |s|) by rw [abs_of_nonneg hs]; ring]
        at this
  · rintro ⟨hm, η, hη, C, P, Q, hb⟩
    refine ⟨aestronglyMeasurable_dlog_iff.2 hm, η, hη, max C |f 1 - P.eval 0|, P, Q, ?_, ?_⟩
    · intro x hx hx1
      rcases hx1.eq_or_lt with rfl | hx1
      · simp
      have := hb (log x)
      beta_reduce at this
      rw [exp_log hx, logTailR, ite_eq_left (log_neg hx hx1), abs_of_neg (log_neg hx hx1),
        show -(η * -log x) = log x * η by ring, ← rpow_def_of_pos hx] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg hx.le _))
    · intro x hx1
      have hx : 0 < x := one_pos.trans_le hx1
      have := hb (log x)
      beta_reduce at this
      rw [exp_log hx, logTailR, ite_eq_right (not_lt.2 (log_nonneg hx1)),
        abs_of_nonneg (log_nonneg hx1),
        show -(η * log x) = log x * (-η) by ring, ← rpow_def_of_pos hx] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg hx.le _))

/-- Polynomials are dominated by exponentials. -/
theorem exists_poly_le_exp (P : ℝ[X]) {η : ℝ} (hη : 0 < η) :
    ∃ C, 0 ≤ C ∧ ∀ s : ℝ, |P.eval s| ≤ C * exp (η * |s|) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨C, hC, h⟩ := hP
    obtain ⟨D, hD, h'⟩ := hQ
    refine ⟨C + D, add_nonneg hC hD, fun s => ?_⟩
    rw [eval_add, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h s) (h' s))
  | monomial n a =>
    refine ⟨|a| * (n.factorial / η ^ n), by positivity, fun s => ?_⟩
    have h := Real.pow_div_factorial_le_exp (η * |s|) (mul_nonneg hη.le (abs_nonneg s)) n
    rw [div_le_iff₀ (by positivity), mul_pow] at h
    rw [eval_monomial, abs_mul, abs_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg a)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith

theorem exists_logTailR_le_exp (P Q : ℝ[X]) {η : ℝ} (hη : 0 < η) :
    ∃ C, 0 ≤ C ∧ ∀ s : ℝ, |logTailR P Q s| ≤ C * exp (η * |s|) := by
  obtain ⟨C, hC, h⟩ := exists_poly_le_exp P hη
  obtain ⟨D, hD, h'⟩ := exists_poly_le_exp Q hη
  refine ⟨max C D, le_max_of_le_left hC, fun s => ?_⟩
  unfold logTailR
  split_ifs
  · exact (h s).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
  · exact (h' s).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)

private theorem fp_exp_le {η δ s : ℝ} (h : δ ≤ η) : exp (-(η * |s|)) ≤ exp (-(δ * |s|)) :=
  exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h (abs_nonneg s)))

theorem ClassER.add (h : ClassER H) (h' : ClassER K) : ClassER fun s => H s + K s := by
  obtain ⟨hm, η, hη, C, P, Q, hb⟩ := h
  obtain ⟨hm', δ, hδ, D, P', Q', hb'⟩ := h'
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (hb 0)
  have hD : 0 ≤ D := by simpa using (abs_nonneg _).trans (hb' 0)
  refine ⟨hm.add hm', min η δ, lt_min hη hδ, C + D, P + P', Q + Q', fun s => ?_⟩
  rw [logTailR_add, add_sub_add_comm, add_mul]
  exact (abs_add_le _ _).trans (add_le_add
    ((hb s).trans (mul_le_mul_of_nonneg_left (fp_exp_le (min_le_left _ _)) hC))
    ((hb' s).trans (mul_le_mul_of_nonneg_left (fp_exp_le (min_le_right _ _)) hD)))

theorem ClassER.mul (h : ClassER H) (h' : ClassER K) : ClassER fun s => H s * K s := by
  obtain ⟨hm, η, hη, C, P, Q, hb⟩ := h
  obtain ⟨hm', δ, hδ, D, P', Q', hb'⟩ := h'
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (hb 0)
  have hD : 0 ≤ D := by simpa using (abs_nonneg _).trans (hb' 0)
  set ε := min η δ / 2 with hε
  have hε0 : 0 < ε := half_pos (lt_min hη hδ)
  have h1 : 2 * ε ≤ η := by rw [hε]; linarith [min_le_left η δ]
  have h2 : 2 * ε ≤ δ := by rw [hε]; linarith [min_le_right η δ]
  obtain ⟨A, hA, ht⟩ := exists_logTailR_le_exp P Q hε0
  obtain ⟨B, hB, ht'⟩ := exists_logTailR_le_exp P' Q' hε0
  refine ⟨hm.mul hm', ε, hε0, C * D + C * B + A * D, P * P', Q * Q', fun s => ?_⟩
  have e0 : exp (-(ε * |s|)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [abs_nonneg s])
  have e1 : exp (-(2 * ε * |s|)) = exp (-(ε * |s|)) * exp (-(ε * |s|)) := by
    rw [← exp_add]; congr 1; ring
  have e2 : exp (-(ε * |s|)) * exp (ε * |s|) = 1 := by rw [← exp_add]; simp
  have b1 := (hb s).trans (mul_le_mul_of_nonneg_left (fp_exp_le h1) hC)
  have b2 := (hb' s).trans (mul_le_mul_of_nonneg_left (fp_exp_le h2) hD)
  have hp := exp_pos (-(ε * |s|))
  rw [e1] at b1 b2
  set E := exp (-(ε * |s|))
  have t1 := mul_le_mul b1 b2 (abs_nonneg _) (by positivity)
  have t2 := mul_le_mul b1 (ht' s) (abs_nonneg _) (by positivity)
  have t3 := mul_le_mul (ht s) b2 (abs_nonneg _) (by positivity)
  have t1' : C * (E * E) * (D * (E * E)) ≤ C * D * E := by
    have : E * E * E ≤ 1 := by nlinarith [mul_nonneg hp.le hp.le]
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ C * D * E)
    linarith
  have t2' : C * (E * E) * (B * exp (ε * |s|)) = C * B * E := by linear_combination C * B * E * e2
  have t3' : A * exp (ε * |s|) * (D * (E * E)) = A * D * E := by linear_combination A * D * E * e2
  rw [logTailR_mul, show H s * K s - logTailR P Q s * logTailR P' Q' s =
    (H s - logTailR P Q s) * (K s - logTailR P' Q' s) + (H s - logTailR P Q s) * logTailR P' Q' s +
      logTailR P Q s * (K s - logTailR P' Q' s) by ring]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul]
  linarith

theorem classER_logTailR (P Q : ℝ[X]) : ClassER (logTailR P Q) :=
  ⟨(measurable_logTailR P Q).aestronglyMeasurable, 1, one_pos, 0, P, Q, fun s => by simp⟩

/-! ### Closure of class E -/

theorem ClassE.congr (h : ClassE f) (e : ∀ x, 0 < x → f x = g x) : ClassE g :=
  classE_iff.2 ((classE_iff.1 h).congr fun s _ => e _ (exp_pos s))

theorem ClassE.add (h : ClassE f) (h' : ClassE g) : ClassE fun x => f x + g x :=
  classE_iff.2 ((classE_iff.1 h).add (classE_iff.1 h'))

theorem ClassE.mul (h : ClassE f) (h' : ClassE g) : ClassE fun x => f x * g x :=
  classE_iff.2 ((classE_iff.1 h).mul (classE_iff.1 h'))

theorem classE_logTail (P Q : ℝ[X]) : ClassE (logTail P Q) :=
  classE_iff.2 (by simpa only [logTail_exp] using classER_logTailR P Q)

theorem classE_const (q : ℝ) : ClassE fun _ => q :=
  (classE_logTail (C q) (C q)).congr fun x _ => by simp [logTail]

theorem classE_zero : ClassE 0 := classE_const 0

theorem classE_log_pow (n : ℕ) : ClassE fun x => log x ^ n :=
  (classE_logTail (X ^ n) (X ^ n)).congr fun x _ => by simp [logTail]

theorem ClassE.const_mul (h : ClassE f) (q : ℝ) : ClassE fun x => q * f x :=
  (classE_const q).mul h

theorem ClassE.sub (h : ClassE f) (h' : ClassE g) : ClassE fun x => f x - g x :=
  (h.add (h'.const_mul (-1))).congr fun x _ => by ring

theorem ClassE.list_sum {β : Type*} (L : List β) {F : β → ℝ → ℝ} (h : ∀ q ∈ L, ClassE (F q)) :
    ClassE fun x => (L.map fun q => F q x).sum := by
  induction L with
  | nil => simpa using classE_const 0
  | cons q L ih =>
    simpa only [List.map_cons, List.sum_cons] using
      (h q (by simp)).add (ih fun r hr => h r (by simp [hr]))

theorem ClassE.indicator_Iio (h : ClassE f) : ClassE fun x => if x < 1 then f x else 0 :=
  ((classE_logTail 1 0).mul h).congr fun x _ => by by_cases hx : x < 1 <;> simp [logTail, hx]

theorem ClassE.indicator_Ioi (h : ClassE f) : ClassE fun x => if 1 < x then f x else 0 := by
  refine classE_iff.2 ((classE_iff.1 ((classE_logTail 0 1).mul h)).congr fun s hs => ?_)
  rcases lt_or_gt_of_ne hs with h | h
  · simp [logTail, h, h.le]
  · simp [logTail, h, h.le]

theorem ClassER.comp_neg (h : ClassER H) : ClassER fun s => H (-s) := by
  obtain ⟨hm, η, hη, C, P, Q, hb⟩ := h
  have h1 : ClassER fun s => H (-s) - logTailR P Q (-s) := by
    refine ⟨(hm.comp_measurePreserving (Measure.measurePreserving_neg volume)).sub
      ((measurable_logTailR P Q).comp measurable_neg).aestronglyMeasurable, η, hη, C, 0, 0,
      fun s => ?_⟩
    simpa [logTailR] using hb (-s)
  refine (h1.add (classER_logTailR (Q.comp (-X)) (P.comp (-X)))).congr fun s hs => ?_
  rcases lt_or_gt_of_ne hs with h | h
  · simp [logTailR, h, h.not_gt]
  · simp [logTailR, h, h.not_gt]

theorem ClassE.comp_inv (h : ClassE f) : ClassE fun x => f x⁻¹ :=
  classE_iff.2 (by simpa only [exp_neg] using (classE_iff.1 h).comp_neg)

/-! ### Class E and finite parts -/

theorem integrable_exp_neg_mul_abs {η : ℝ} (hη : 0 < η) :
    Integrable fun s : ℝ => exp (-(η * |s|)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_exp_mul_Iic hη 0).congr_fun (fun s hs => ?_) measurableSet_Iic
    simp only [abs_of_nonpos (mem_Iic.1 hs)]
    ring_nf
  · refine (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hη) 0).congr_fun (fun s hs => ?_)
      measurableSet_Ioi
    simp only [abs_of_pos (mem_Ioi.1 hs)]
    ring_nf

/-- The error of a class E function is integrable against every power of `s = log x`. -/
theorem ClassER.exists_moments (h : ClassER H) : ∃ P Q : ℝ[X],
    ∀ n : ℕ, Integrable fun s => s ^ n * (H s - logTailR P Q s) := by
  obtain ⟨hm, η, hη, C, P, Q, hb⟩ := h
  refine ⟨P, Q, fun n => ?_⟩
  obtain ⟨D, hD, hp⟩ := exists_poly_le_exp (X ^ n) (half_pos hη)
  refine Integrable.mono' ((integrable_exp_neg_mul_abs (half_pos hη)).const_mul (D * C))
    ((continuous_pow n).aestronglyMeasurable.mul
      (hm.sub (measurable_logTailR P Q).aestronglyMeasurable)) (.of_forall fun s => ?_)
  have h1 := mul_le_mul (hp s) (hb s) (abs_nonneg _) (by positivity)
  rw [eval_pow, eval_X, ← abs_mul] at h1
  refine h1.trans_eq ?_
  rw [mul_mul_mul_comm, ← exp_add]
  congr 2
  ring

theorem ClassER.exists_hasFPR (h : ClassER H) : ∃ c, HasFPR H c := by
  obtain ⟨P, Q, hi⟩ := h.exists_moments
  exact ⟨_, P, Q, by simpa using hi 0, rfl⟩

theorem ClassE.fpable (h : ClassE f) : FPable f :=
  (classE_iff.1 h).exists_hasFPR.imp fun _ => hasFP_iff.2

theorem FPable.congr (h : FPable f) (e : ∀ x, 0 < x → f x = g x) : FPable g :=
  h.imp fun _ hc => hc.congr e

theorem FPable.add (h : FPable f) (h' : FPable g) : FPable fun x => f x + g x :=
  (h.hasFP.add h'.hasFP).fpable

theorem FPable.const_mul (h : FPable f) (q : ℝ) : FPable fun x => q * f x :=
  (h.hasFP.const_mul q).fpable

theorem fpable_of_integrable (h : Integrable f dlogMeasure) : FPable f :=
  (hasFP_of_integrable h).fpable

/-- The finite part for `f = f₁ + f₂` with `f₁` in class E and `f₂` integrable, in terms of
the logarithmic polynomials of `f₁`. -/
theorem fp_add_eq {f₁ f₂ : ℝ → ℝ} {P Q : ℝ[X]}
    (h₁ : Integrable (fun x => f₁ x - logTail P Q x) dlogMeasure)
    (h₂ : Integrable f₂ dlogMeasure) : FP (fun x => f₁ x + f₂ x) =
      (∫ x in Ioo 0 1, (f₁ x - P.eval (log x)) / x) +
        (∫ x in Ici 1, (f₁ x - Q.eval (log x)) / x) + ∫ x in Ioi 0, f₂ x / x := by
  have h : HasFP f₁ (∫ x, (f₁ x - logTail P Q x) ∂dlogMeasure) := ⟨P, Q, h₁, rfl⟩
  rw [(h.add (hasFP_of_integrable h₂)).fp_eq, ← integral_dlog_eq]
  congr 1
  have hi : IntegrableOn (fun x => (f₁ x - logTail P Q x) / x) (Ioi 0) := by
    unfold dlogMeasure at h₁
    rw [integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)] at h₁
    refine IntegrableOn.congr_fun (s := Ioi 0) h₁ (fun x hx => ?_) measurableSet_Ioi
    rw [ENNReal.toReal_ofReal (inv_nonneg.2 (le_of_lt hx)), smul_eq_mul]
    ring
  have hd : Disjoint (Ioo (0 : ℝ) 1) (Ici 1) :=
    Set.disjoint_left.2 fun x hx hx' => absurd hx.2 (not_lt.2 hx')
  have hs : Ici (1 : ℝ) ⊆ Ioi 0 := fun x hx => one_pos.trans_le (mem_Ici.1 hx)
  rw [integral_dlog_eq, ← Ioo_union_Ici_eq_Ioi (zero_lt_one' ℝ), setIntegral_union hd
    measurableSet_Ici (hi.mono_set Ioo_subset_Ioi_self) (hi.mono_set hs)]
  congr 1
  · refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    simp only [logTail, ite_eq_left hx.2]
  · refine setIntegral_congr_fun measurableSet_Ici fun x hx => ?_
    simp only [logTail, ite_eq_right (not_lt.2 (mem_Ici.1 hx))]

end QED.Polylog
