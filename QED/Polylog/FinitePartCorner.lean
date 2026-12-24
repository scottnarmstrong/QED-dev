/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.FinitePartClass
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Polynomial

/-!
# The two iterated finite parts of a corner term

In logarithmic coordinates the corner term is `1_{t < 0} tᵏ H (s - t)`. Write `H = G + tail P Q`,
with `G` integrable against all powers.

* First in `s`: translation adds a polynomial in `t`, so the outer function is a polynomial on
  `t < 0`, with finite part zero (`corner_fst`).
* First in `t`: the cut is in `t` itself. The inner value is `cornerInner`, the integral of
  `tᵏ G (s - t)` over `t < 0` plus, for `s < 0`, a polynomial in `s` that comes from the tails
  (`corner_snd_inner`). For `s < 0` one subtracts the integral over all `t`, again a polynomial,
  and Fubini gives `-∫ G u (-u)ᵏ⁺¹ / (k + 1)` (`corner_snd_outer`).
-/

@[expose] public section

open MeasureTheory Set Polynomial Real Filter Topology

namespace QED.Polylog

variable {H G : ℝ → ℝ} {P Q : ℝ[X]} {k : ℕ}

/-! ### Polynomial dependence on the parameter -/

theorem exists_poly_primitive (p : ℝ[X]) :
    ∃ r : ℝ[X], ∀ a : ℝ, ∫ u in (0)..a, p.eval u = r.eval a := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨r, hr⟩ := hp
    obtain ⟨r', hr'⟩ := hq
    refine ⟨r + r', fun a => ?_⟩
    simp only [eval_add]
    rw [intervalIntegral.integral_add (p.continuous.intervalIntegrable _ _)
      (q.continuous.intervalIntegrable _ _), hr, hr']
  | monomial n c =>
    refine ⟨monomial (n + 1) (c / (n + 1)), fun a => ?_⟩
    simp only [eval_monomial, intervalIntegral.integral_const_mul, integral_pow]
    simp
    ring

theorem exists_poly_convolution (k : ℕ) (p : ℝ[X]) :
    ∃ r : ℝ[X], ∀ s : ℝ, ∫ t in s..0, t ^ k * p.eval (s - t) = r.eval s := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨r, hr⟩ := hp
    obtain ⟨r', hr'⟩ := hq
    refine ⟨r + r', fun s => ?_⟩
    have hc (p : ℝ[X]) : Continuous fun t : ℝ => t ^ k * p.eval (s - t) :=
      (continuous_pow k).mul (p.continuous.comp (continuous_sub_left s))
    simp only [eval_add, mul_add]
    rw [intervalIntegral.integral_add ((hc p).intervalIntegrable _ _)
      ((hc q).intervalIntegrable _ _), hr, hr']
  | monomial n c =>
    refine ⟨monomial (k + n + 1) (c * ∫ τ in (1 : ℝ)..0, τ ^ k * (1 - τ) ^ n), fun s => ?_⟩
    have h := intervalIntegral.mul_integral_comp_mul_left (a := 1) (b := 0)
      (f := fun t : ℝ => t ^ k * (c * (s - t) ^ n)) s
    rw [mul_one, mul_zero] at h
    simp only [eval_monomial]
    rw [← h, mul_right_comm, mul_comm (c * s ^ (k + n + 1)), mul_comm s,
      ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    rw [show s - s * τ = s * (1 - τ) by ring, mul_pow, mul_pow]
    ring

private theorem fp_shift_expand (G : ℝ → ℝ) (k : ℕ) (s u : ℝ) : (s - u) ^ k * G u =
    ∑ m ∈ Finset.range (k + 1), s ^ m * ((-1) ^ (k - m) * k.choose m) * (u ^ (k - m) * G u) := by
  rw [sub_eq_add_neg, add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [neg_pow]
  ring

theorem integrable_pow_mul_shift (hG : ∀ n : ℕ, Integrable fun u => u ^ n * G u) (k : ℕ) (s : ℝ) :
    Integrable fun t => t ^ k * G (s - t) := by
  have h : Integrable fun u => (s - u) ^ k * G u := by
    simp only [fp_shift_expand]
    exact integrable_finsetSum _ fun m _ => (hG (k - m)).const_mul _
  simpa only [sub_sub_cancel] using h.comp_sub_left s

theorem exists_poly_shift (hG : ∀ n : ℕ, Integrable fun u => u ^ n * G u) (k : ℕ) :
    ∃ r : ℝ[X], ∀ s : ℝ, ∫ t, t ^ k * G (s - t) = r.eval s := by
  refine ⟨∑ m ∈ Finset.range (k + 1),
    monomial m ((-1) ^ (k - m) * k.choose m * ∫ u, u ^ (k - m) * G u), fun s => ?_⟩
  have h := integral_sub_left_eq_self (fun u => (s - u) ^ k * G u) volume s
  simp only [sub_sub_cancel] at h
  rw [h]
  simp only [fp_shift_expand]
  rw [integral_finsetSum _ fun m _ => (hG (k - m)).const_mul _, eval_finsetSum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_const_mul, eval_monomial]
  ring

/-! ### First in `s` -/

theorem corner_fst (hi : Integrable fun s => H s - logTailR P Q s) (k : ℕ) :
    ∃ g : ℝ → ℝ, (∀ t, HasFPR (fun s => if t < 0 then t ^ k * H (s - t) else 0) (g t)) ∧
      HasFPR g 0 := by
  obtain ⟨r, hr⟩ := exists_poly_primitive (Q - P)
  obtain ⟨c, hc⟩ : ∃ c, c = ∫ s, (H s - logTailR P Q s) := ⟨_, rfl⟩
  refine ⟨logTailR (X ^ k * (C c + r.comp (-X))) 0, fun t => ?_, hasFPR_logTailR _ _⟩
  by_cases ht : t < 0
  · have h := (hasFPR_translate hi (-t)).const_mul (t ^ k)
    rw [hr, ← hc] at h
    simpa [logTailR, ht, sub_eq_add_neg] using h
  · simpa [logTailR, ht] using
      hasFPR_of_integrable (H := fun _ => 0) (integrable_zero ℝ ℝ volume)

/-! ### First in `t` -/

/-- The finite part in `t` of `1_{t < 0} tᵏ (G + tail P Q) (s - t)`. -/
noncomputable def cornerInner (G : ℝ → ℝ) (P Q : ℝ[X]) (k : ℕ) (s : ℝ) : ℝ :=
  (∫ t in Iio 0, t ^ k * G (s - t)) +
    if s < 0 then ∫ t in s..0, t ^ k * (P - Q).eval (s - t) else 0

theorem corner_snd_inner (hG : ∀ n : ℕ, Integrable fun u => u ^ n * (H u - logTailR P Q u))
    (k : ℕ) (s : ℝ) : HasFPR (fun t => if t < 0 then t ^ k * H (s - t) else 0)
      (cornerInner (fun u => H u - logTailR P Q u) P Q k s) := by
  have h1 := (integrable_pow_mul_shift hG k s).indicator (measurableSet_Iio (a := (0 : ℝ)))
  have hc : Continuous fun t : ℝ => t ^ k * (P - Q).eval (s - t) :=
    (continuous_pow k).mul ((P - Q).continuous.comp (continuous_sub_left s))
  have h2 : Integrable ((Ioo s 0).indicator fun t : ℝ => t ^ k * (P - Q).eval (s - t)) :=
    (integrable_indicator_iff measurableSet_Ioo).2
      (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  have e : (fun t => (if t < 0 then t ^ k * H (s - t) else 0) -
      logTailR (X ^ k * Q.comp (C s - X)) 0 t) = fun t =>
      (Iio 0).indicator (fun t => t ^ k * (H (s - t) - logTailR P Q (s - t))) t +
        (Ioo s 0).indicator (fun t => t ^ k * (P - Q).eval (s - t)) t := by
    funext t
    by_cases ht : t < 0 <;> by_cases hs : s < t
    · simp [logTailR, ht, hs, indicator]; ring
    · simp [logTailR, ht, hs, indicator]; ring
    · simp [logTailR, ht, indicator]
    · simp [logTailR, ht, indicator]
  refine ⟨X ^ k * Q.comp (C s - X), 0, by rw [e]; exact h1.add h2, ?_⟩
  rw [e, integral_add h1 h2, integral_indicator measurableSet_Iio,
    integral_indicator measurableSet_Ioo, cornerInner]
  congr 1
  split_ifs with hs
  · rw [intervalIntegral.integral_of_le hs.le, integral_Ioc_eq_integral_Ioo]
  · rw [Ioo_eq_empty hs, setIntegral_empty]

/-- The kernel of the outer integral: `tᵏ` for `t < 0 ≤ u + t`, `-tᵏ` for `u + t < 0 ≤ t`. -/
noncomputable def cornerKernel (k : ℕ) (u t : ℝ) : ℝ :=
  if t < 0 then (if 0 ≤ u + t then t ^ k else 0) else if u + t < 0 then -t ^ k else 0

theorem measurable_cornerKernel (k : ℕ) : Measurable (Function.uncurry (cornerKernel k)) := by
  unfold cornerKernel Function.uncurry
  refine Measurable.ite (measurableSet_lt measurable_snd measurable_const)
    (Measurable.ite (measurableSet_le measurable_const (by fun_prop)) (by fun_prop)
      measurable_const)
    (Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop)
      measurable_const)

theorem cornerKernel_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    cornerKernel k u = (Ico (-u) 0).indicator fun t => t ^ k := by
  funext t
  by_cases ht : t < 0
  · by_cases h : 0 ≤ u + t
    · simp [cornerKernel, ht, h, indicator, neg_le_iff_add_nonneg']
    · simp [cornerKernel, ht, h, indicator, neg_le_iff_add_nonneg']
  · simp [cornerKernel, ht, indicator, show ¬ u + t < 0 by linarith]

theorem cornerKernel_of_neg {u : ℝ} (hu : u < 0) :
    cornerKernel k u = (Ico 0 (-u)).indicator fun t => -t ^ k := by
  funext t
  by_cases ht : t < 0
  · simp [cornerKernel, ht, indicator, show ¬ 0 ≤ u + t by linarith, not_le.2 ht]
  · by_cases h : u + t < 0
    · simp [cornerKernel, ht, h, indicator, lt_neg_iff_add_neg', not_lt.1 ht]
    · simp [cornerKernel, ht, h, indicator, lt_neg_iff_add_neg']

private theorem fp_integral_abs_indicator {S : Set ℝ} (hS : MeasurableSet S) (f : ℝ → ℝ) :
    ∫ t, |S.indicator f t| = ∫ t in S, ‖f t‖ := by
  rw [← integral_indicator hS]
  congr 1 with t
  by_cases h : t ∈ S <;> simp [h]

theorem cornerKernel_integral (k : ℕ) (u : ℝ) : Integrable (cornerKernel k u) ∧
    ∫ t, cornerKernel k u t = -((-u) ^ (k + 1) / (k + 1)) ∧
    ∫ t, |cornerKernel k u t| ≤ |u| ^ (k + 1) := by
  have hc : Continuous fun t : ℝ => t ^ k := continuous_pow k
  rcases le_or_gt 0 u with hu | hu
  · rw [cornerKernel_of_nonneg hu]
    refine ⟨(integrable_indicator_iff measurableSet_Ico).2
      (hc.integrableOn_Icc.mono_set Ico_subset_Icc_self), ?_, ?_⟩
    · rw [integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith), integral_pow]
      simp
      ring
    · rw [fp_integral_abs_indicator measurableSet_Ico]
      refine (Real.le_norm_self _).trans ((norm_setIntegral_le_of_norm_le_const (C := |u| ^ k)
        measure_Ico_lt_top fun t ht => ?_).trans_eq ?_)
      · rw [norm_norm, norm_pow, abs_of_nonneg hu]
        exact pow_le_pow_left₀ (norm_nonneg t) (abs_le.2 ⟨ht.1, by linarith [ht.2]⟩) k
      · rw [measureReal_def, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith),
          abs_of_nonneg hu]
        ring
  · rw [cornerKernel_of_neg hu]
    refine ⟨(integrable_indicator_iff measurableSet_Ico).2
      (hc.neg.integrableOn_Icc.mono_set Ico_subset_Icc_self), ?_, ?_⟩
    · rw [integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_neg,
        integral_pow]
      simp
    · rw [fp_integral_abs_indicator measurableSet_Ico]
      refine (Real.le_norm_self _).trans ((norm_setIntegral_le_of_norm_le_const (C := |u| ^ k)
        measure_Ico_lt_top fun t ht => ?_).trans_eq ?_)
      · rw [norm_norm, norm_neg, norm_pow, abs_of_neg hu]
        exact pow_le_pow_left₀ (norm_nonneg t) (abs_le.2 ⟨by linarith [ht.1], ht.2.le⟩) k
      · rw [measureReal_def, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith),
          abs_of_neg hu]
        ring

theorem integrable_corner_prod (hG : ∀ n : ℕ, Integrable fun u => u ^ n * G u) (k : ℕ) :
    Integrable (fun z : ℝ × ℝ => G z.1 * cornerKernel k z.1 z.2) (volume.prod volume) := by
  have h0 : Integrable G := by simpa using hG 0
  have hm : AEStronglyMeasurable (fun z : ℝ × ℝ => G z.1 * cornerKernel k z.1 z.2)
      (volume.prod volume) :=
    h0.aestronglyMeasurable.comp_fst.mul (measurable_cornerKernel k).aestronglyMeasurable
  refine (integrable_prod_iff hm).2
    ⟨.of_forall fun u => (cornerKernel_integral k u).1.const_mul (G u), ?_⟩
  refine (hG (k + 1)).norm.mono' hm.norm.integral_prod_right' (.of_forall fun u => ?_)
  simp only [norm_mul, integral_const_mul, Real.norm_eq_abs, abs_abs, abs_pow]
  rw [abs_of_nonneg (integral_nonneg fun t => abs_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (cornerKernel_integral k u).2.2 (abs_nonneg _)

theorem corner_snd_outer (hG : ∀ n : ℕ, Integrable fun u => u ^ n * G u) (P Q : ℝ[X]) (k : ℕ) :
    HasFPR (cornerInner G P Q k) (-∫ u, G u * ((-u) ^ (k + 1) / (k + 1))) := by
  obtain ⟨r, hr⟩ := exists_poly_shift hG k
  obtain ⟨r', hr'⟩ := exists_poly_convolution k (P - Q)
  have hI := integrable_corner_prod hG k
  have hS : Integrable (fun z : ℝ × ℝ => G (z.1 - z.2) * cornerKernel k (z.1 - z.2) z.2)
      (volume.prod volume) :=
    (measurePreserving_sub_prod volume volume).integrable_comp_of_integrable hI
  have e (s : ℝ) : cornerInner G P Q k s - logTailR (r + r') 0 s =
      ∫ t, G (s - t) * cornerKernel k (s - t) t := by
    have hi := integrable_pow_mul_shift hG k s
    by_cases hs : s < 0
    · have h := integral_add_compl (measurableSet_Iio (a := (0 : ℝ))) hi
      rw [hr, compl_Iio] at h
      have h2 : ∫ t, G (s - t) * cornerKernel k (s - t) t =
          -∫ t in Ici 0, t ^ k * G (s - t) := by
        rw [← integral_neg, ← integral_indicator measurableSet_Ici]
        congr 1 with t
        by_cases ht : t < 0
        · simp [cornerKernel, ht, hs]
        · simp [cornerKernel, ht, hs, not_lt.1 ht, mul_comm]
      rw [h2, cornerInner, logTailR, ite_eq_left hs, ite_eq_left hs, hr', eval_add, ← h]
      ring
    · have h2 : ∫ t, G (s - t) * cornerKernel k (s - t) t =
          ∫ t in Iio 0, t ^ k * G (s - t) := by
        rw [← integral_indicator measurableSet_Iio]
        congr 1 with t
        by_cases ht : t < 0
        · simp [cornerKernel, ht, not_lt.1 hs, mul_comm]
        · simp [cornerKernel, ht, hs]
      rw [h2, cornerInner, logTailR, ite_eq_right hs, ite_eq_right hs]
      simp
  refine ⟨r + r', 0, ?_, ?_⟩
  · simp only [e]
    exact hS.integral_prod_left
  · simp only [e]
    rw [integral_integral_swap hS]
    have h1 (t : ℝ) : ∫ s, G (s - t) * cornerKernel k (s - t) t =
        ∫ u, G u * cornerKernel k u t :=
      integral_sub_right_eq_self (fun u => G u * cornerKernel k u t) t
    simp only [h1]
    rw [← integral_integral_swap hI, ← integral_neg]
    simp only [integral_const_mul, (cornerKernel_integral k _).2.1, mul_neg]

/-- The right side of the swap rule for one corner term. -/
theorem corner_moment (hG : ∀ n : ℕ, Integrable fun u => u ^ n * (H u - logTailR P Q u)) (k : ℕ) :
    HasFPR (fun u => H u * (-u) ^ (k + 1) / (k + 1))
      (∫ u, (H u - logTailR P Q u) * ((-u) ^ (k + 1) / (k + 1))) := by
  let q : ℝ[X] := C (((k : ℝ) + 1)⁻¹) * (-X) ^ (k + 1)
  have e : (fun u => H u * (-u) ^ (k + 1) / (k + 1) - logTailR (P * q) (Q * q) u) =
      fun u => (H u - logTailR P Q u) * ((-u) ^ (k + 1) / (k + 1)) := by
    funext u
    have : logTailR q q u = (-u) ^ (k + 1) / (k + 1) := by
      simp [logTailR, q]
      ring
    rw [logTailR_mul, this]
    ring
  refine ⟨P * q, Q * q, ?_, by rw [e]⟩
  rw [e]
  refine ((hG (k + 1)).const_mul ((-1) ^ (k + 1) / (k + 1))).congr (.of_forall fun u => ?_)
  beta_reduce
  rw [neg_pow u]
  ring

end QED.Polylog
