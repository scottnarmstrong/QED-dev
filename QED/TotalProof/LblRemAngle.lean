/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblRemParts
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The angle in the remainder estimate

* `partAngle`: the statement `PartAngle`, from an antiderivative of `√(1 - t²)/(a + b t)`; the bound
  is the exact value;
* `partPair`, `partPairFree`: the statements `PartPair` and `PartPairFree`. The part of the
  integrand without the denominator is odd up to the difference `P t - P (-t)`.
-/

public section

open MeasureTheory Set

namespace QED.TotalProof.Lbl

/-! ### The exact integral -/

private theorem one_sub_sq_pos {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - t ^ 2 := by
  nlinarith [ht.1, ht.2]

private theorem hasDerivAt_sqrt_one_sub {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => √(1 - t ^ 2)) (-t / √(1 - t ^ 2)) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * t)) t := by
    simpa using (hasDerivAt_pow 2 t).const_sub 1
  refine (h1.sqrt (one_sub_sq_pos ht).ne').congr_deriv ?_
  have := (Real.sqrt_pos.2 (one_sub_sq_pos ht)).ne'
  field_simp

/-- The integral from an antiderivative of a nonnegative function. -/
private theorem integral_of_deriv {F f : ℝ → ℝ} {v : ℝ} (hc : ContinuousOn F (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt F (f t) t) (h0 : ∀ t ∈ Ioo (-1 : ℝ) 1, 0 ≤ f t)
    (hv : F 1 - F (-1) = v) :
    IntegrableOn f (Ioo (-1) 1) ∧ ∫ t in Ioo (-1 : ℝ) 1, f t = v := by
  have h1 : (-1 : ℝ) ≤ 1 := by norm_num
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc hd h0
  refine ⟨hi.mono_set Ioo_subset_Ioc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h1 hc hd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le h1).2 hi), hv]

/-- `∫ √(1 - t²)/(a + b t) dt = π (a - D)/b²` with `D² = a² - b²`. -/
private theorem integral_sqrt_div_linear {a b D : ℝ} (hb : 0 < b) (hD : 0 ≤ D)
    (hab : D ^ 2 = a ^ 2 - b ^ 2) (ha : 0 < a) :
    IntegrableOn (fun t => √(1 - t ^ 2) / (a + b * t)) (Ioo (-1) 1) ∧
      ∫ t in Ioo (-1 : ℝ) 1, √(1 - t ^ 2) / (a + b * t) = Real.pi * (a - D) / b ^ 2 := by
  have hba : b ≤ a := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg D]) ha.le |>.2
  have hpos (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 < a + b * t := by nlinarith [ht.1]
  have h0 (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 ≤ √(1 - t ^ 2) / (a + b * t) :=
    div_nonneg (Real.sqrt_nonneg _) (hpos t ht).le
  have hcs : Continuous fun t : ℝ => √(1 - t ^ 2) := by fun_prop
  -- the first two terms of the antiderivative
  have hd1 (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt (fun t => √(1 - t ^ 2) / b + a / b ^ 2 * Real.arcsin t)
        (√(1 - t ^ 2) / (a + b * t) + D ^ 2 / (b ^ 2 * (a + b * t) * √(1 - t ^ 2))) t := by
    refine (((hasDerivAt_sqrt_one_sub ht).div_const b).add
      ((Real.hasDerivAt_arcsin ht.1.ne' ht.2.ne).const_mul (a / b ^ 2))).congr_deriv ?_
    have h1 := (hpos t ht).ne'
    have h2 := (Real.sqrt_pos.2 (one_sub_sq_pos ht)).ne'
    have h3 := Real.sq_sqrt (one_sub_sq_pos ht).le
    rw [hab]
    generalize hc : a + b * t = c at h1 ⊢
    generalize √(1 - t ^ 2) = r at h2 h3 ⊢
    field_simp
    linear_combination (b * t - a) * hc - b ^ 2 * h3
  rcases hD.eq_or_lt with hD0 | hD0
  · refine integral_of_deriv (F := fun t => √(1 - t ^ 2) / b + a / b ^ 2 * Real.arcsin t)
      (by fun_prop) (fun t ht => (hd1 t ht).congr_deriv ?_) h0 ?_
    · rw [← hD0]; simp
    · rw [← hD0]
      norm_num [Real.arcsin_neg]
      ring
  · have hba' : b < a := lt_of_le_of_ne hba fun h => by
      rw [h, sub_self] at hab
      exact (pow_pos hD0 2).ne' hab
    have hpos' (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : a + b * t ≠ 0 := by nlinarith [ht.1]
    refine integral_of_deriv (F := fun t => √(1 - t ^ 2) / b + a / b ^ 2 * Real.arcsin t -
      D / b ^ 2 * Real.arcsin ((b + a * t) / (a + b * t))) ?_ (fun t ht => ?_) h0 ?_
    · have hq : ContinuousOn (fun t => (b + a * t) / (a + b * t)) (Icc (-1) 1) :=
        ContinuousOn.div (by fun_prop) (by fun_prop) hpos'
      exact ContinuousOn.sub (by fun_prop)
        (continuousOn_const.mul (Real.continuous_arcsin.comp_continuousOn hq))
    · have h1 := hpos t ht
      have hs := one_sub_sq_pos ht
      have hr := Real.sqrt_pos.2 hs
      have hx : 1 - ((b + a * t) / (a + b * t)) ^ 2 = (D * √(1 - t ^ 2) / (a + b * t)) ^ 2 := by
        rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hs.le, hab]
        field_simp
        ring
      have hx0 : 0 < D * √(1 - t ^ 2) / (a + b * t) := by positivity
      have hx1 : ((b + a * t) / (a + b * t)) ^ 2 < 1 := by
        linarith [pow_pos hx0 2]
      have hx2 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hx1)
      have hq : HasDerivAt (fun t => (b + a * t) / (a + b * t)) (D ^ 2 / (a + b * t) ^ 2) t := by
        have n1 : HasDerivAt (fun t => b + a * t) a t := by
          simpa using ((hasDerivAt_id t).const_mul a).const_add b
        have n2 : HasDerivAt (fun t => a + b * t) b t := by
          simpa using ((hasDerivAt_id t).const_mul b).const_add a
        refine (n1.div n2 h1.ne').congr_deriv ?_
        rw [hab]
        ring
      have h4 := (Real.hasDerivAt_arcsin hx2.1.ne' hx2.2.ne).comp t hq
      refine ((hd1 t ht).sub (h4.const_mul (D / b ^ 2))).congr_deriv ?_
      rw [hx, Real.sqrt_sq hx0.le]
      have := h1.ne'
      have := hr.ne'
      field_simp
      ring
    · have e1 : (b + a * 1) / (a + b * 1) = 1 := by
        rw [div_eq_one_iff_eq (by linarith)]; ring
      have e2 : (b + a * -1) / (a + b * -1) = -1 := by
        rw [div_eq_iff (by linarith)]; ring
      simp only [e1, e2]
      norm_num [Real.arcsin_neg]
      ring

/-- The integral over the angle with the denominator `Q₃²`: the exact value. -/
theorem integral_sqrt_div_thirdSq {Q₁ Q₂ : ℝ} (h1 : 0 < Q₁) (h2 : 0 < Q₂) :
    IntegrableOn (fun t => √(1 - t ^ 2) / thirdSq Q₁ Q₂ t) (Ioo (-1) 1) ∧
      ∫ t in Ioo (-1 : ℝ) 1, √(1 - t ^ 2) / thirdSq Q₁ Q₂ t =
        Real.pi / (2 * max Q₁ Q₂ ^ 2) := by
  have h := integral_sqrt_div_linear (a := Q₁ ^ 2 + Q₂ ^ 2) (b := 2 * Q₁ * Q₂)
    (D := |Q₁ ^ 2 - Q₂ ^ 2|) (by positivity) (abs_nonneg _) (by rw [sq_abs]; ring) (by positivity)
  have e (t : ℝ) : Q₁ ^ 2 + Q₂ ^ 2 + 2 * Q₁ * Q₂ * t = thirdSq Q₁ Q₂ t := by unfold thirdSq; ring
  simp only [e] at h
  refine ⟨h.1, h.2.trans ?_⟩
  rcases le_total Q₁ Q₂ with hq | hq
  · rw [max_eq_right hq, abs_of_nonpos (by nlinarith)]
    field_simp
    ring
  · rw [max_eq_left hq, abs_of_nonneg (by nlinarith)]
    field_simp
    ring

/-- Part A1. -/
theorem partAngle : PartAngle := fun _ _ h1 h2 =>
  ⟨(integral_sqrt_div_thirdSq h1 h2).1, (integral_sqrt_div_thirdSq h1 h2).2.le⟩

/-! ### The pairing -/

private theorem integrable_sqrt : IntegrableOn (fun t : ℝ => √(1 - t ^ 2)) (Ioo (-1) 1) :=
  (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self

private theorem integral_sqrt : ∫ t in Ioo (-1 : ℝ) 1, √(1 - t ^ 2) = Real.pi / 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
    integral_sqrt_one_sub_sq]

private theorem integral_mul_sqrt : ∫ t in (0 : ℝ)..1, t * √(1 - t ^ 2) = 1 / 3 := by
  have hc : Continuous fun t : ℝ => -(√(1 - t ^ 2) ^ 3 / 3) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc.continuousOn
    (fun t ht => ?_) ((by fun_prop : Continuous fun t : ℝ =>
      t * √(1 - t ^ 2)).intervalIntegrable _ _)]
  · norm_num
  · have ht' : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    refine (((hasDerivAt_sqrt_one_sub ht').pow 3).div_const 3).neg.congr_deriv ?_
    have := (Real.sqrt_pos.2 (one_sub_sq_pos ht')).ne'
    push_cast
    field_simp

/-- An integral is bounded by the integral of a majorant. -/
private theorem abs_integral_le {f φ : ℝ → ℝ} (hφ : IntegrableOn φ (Ioo (-1) 1))
    (h : ∀ t ∈ Ioo (-1 : ℝ) 1, |f t| ≤ φ t) :
    |∫ t in Ioo (-1 : ℝ) 1, f t| ≤ ∫ t in Ioo (-1 : ℝ) 1, φ t := by
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hφ ((ae_restrict_mem measurableSet_Ioo).mono
    fun t ht => (Real.norm_eq_abs _).trans_le (h t ht))

private theorem integrable_of_le {f φ : ℝ → ℝ} (hf : Measurable f)
    (hφ : IntegrableOn φ (Ioo (-1) 1)) (h : ∀ t ∈ Ioo (-1 : ℝ) 1, |f t| ≤ φ t) :
    IntegrableOn f (Ioo (-1) 1) :=
  Integrable.mono' hφ hf.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioo).mono h)

/-- The integral of an odd function times `P`: only the difference `P t - P (-t)` contributes. -/
private theorem abs_integral_odd_le {G L mg : ℝ} {P g : ℝ → ℝ} (mP : Measurable P)
    (mg' : Measurable g) (og : ∀ t, g (-t) = -g t) (bP : ∀ t ∈ Ioo (-1 : ℝ) 1, |P t| ≤ G)
    (dP : ∀ t ∈ Ioo (0 : ℝ) 1, |P t - P (-t)| ≤ L * t)
    (bg : ∀ t ∈ Ioo (-1 : ℝ) 1, |g t| ≤ mg) :
    IntegrableOn (fun t => √(1 - t ^ 2) * g t * P t) (Ioo (-1) 1) ∧
      |∫ t in Ioo (-1 : ℝ) 1, √(1 - t ^ 2) * g t * P t| ≤ mg * L / 3 := by
  have hi : IntegrableOn (fun t => √(1 - t ^ 2) * g t * P t) (Ioo (-1) 1) := by
    refine integrable_of_le (by fun_prop) (integrable_sqrt.mul_const (mg * G)) fun t ht => ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (bg t ht) (bP t ht) (abs_nonneg _)
      ((abs_nonneg _).trans (bg t ht))) (Real.sqrt_nonneg _)
  refine ⟨hi, ?_⟩
  have hii : IntervalIntegrable (fun t => √(1 - t ^ 2) * g t * P t) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 hi
  have i1 : IntervalIntegrable (fun t => √(1 - t ^ 2) * g t * P t) volume (-1) 0 :=
    hii.mono_set (by rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
                     exact Icc_subset_Icc_right zero_le_one)
  have i2 : IntervalIntegrable (fun t => √(1 - t ^ 2) * g t * P t) volume 0 1 :=
    hii.mono_set (by rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
                     exact Icc_subset_Icc_left (by norm_num))
  have i3 : IntervalIntegrable (fun t => √(1 - (-t) ^ 2) * g (-t) * P (-t)) volume 0 1 := by
    have h := ((IntervalIntegrable.iff_comp_neg (by simp)).1 i1).symm
    simpa using h
  have e : ∫ t in Ioo (-1 : ℝ) 1, √(1 - t ^ 2) * g t * P t =
      ∫ t in (0 : ℝ)..1, √(1 - t ^ 2) * g t * (P t - P (-t)) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      ← intervalIntegral.integral_add_adjacent_intervals i1 i2]
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := 1)
      fun t => √(1 - t ^ 2) * g t * P t
    rw [neg_zero] at h
    rw [← h, ← intervalIntegral.integral_add i3 i2]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [og, neg_sq]
    ring
  have hb : ∀ t ∈ Ioo (0 : ℝ) 1, |√(1 - t ^ 2) * g t * (P t - P (-t))| ≤
      mg * L * (t * √(1 - t ^ 2)) := fun t ht => by
    have ht' : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (bg t ht') (dP t ht) (abs_nonneg _)
      ((abs_nonneg _).trans (bg t ht'))) (Real.sqrt_nonneg _)).trans_eq (by ring)
  have hφ : Continuous fun t : ℝ => mg * L * (t * √(1 - t ^ 2)) := by fun_prop
  rw [e, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hφ.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    ((ae_restrict_mem measurableSet_Ioo).mono
      fun t ht => (Real.norm_eq_abs _).trans_le (hb t ht))).trans_eq ?_
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, integral_mul_sqrt]
  ring

private theorem third_const {x : ℝ} (hx : 0 ≤ x) : 4 * x / 3 ≤ Real.pi / 2 * (0.85 * x) := by
  nlinarith [Real.pi_gt_d2]

private theorem thirdSq_pos_of {Q₁ Q₂ t : ℝ} (h1 : 0 < Q₁) (h2 : 0 < Q₂) (ht : -1 < t) :
    0 < thirdSq Q₁ Q₂ t := by
  have := mul_pos (mul_pos h1 h2) (by linarith : 0 < 1 + t)
  unfold thirdSq
  nlinarith [sq_nonneg (Q₁ - Q₂)]

section Pair

variable {Q₁ Q₂ G k mg mh W a b : ℝ} {P g h r : ℝ → ℝ}

/-- The two odd parts. -/
private theorem odd_parts (d : PairData Q₁ Q₂ G k mg mh W P g h r) :
    0 ≤ G ∧ 0 ≤ mg ∧ 0 ≤ mh ∧ 0 ≤ W ∧
    (IntegrableOn (fun t => √(1 - t ^ 2) * g t * P t) (Ioo (-1) 1) ∧
      |∫ t in Ioo (-1 : ℝ) 1, √(1 - t ^ 2) * g t * P t| ≤
        Real.pi / 2 * (0.85 * (mg * (k * (Q₁ * Q₂) / max Q₁ Q₂ ^ 2 * G)))) ∧
    IntegrableOn (fun t => √(1 - t ^ 2) * h t * P t) (Ioo (-1) 1) ∧
      |∫ t in Ioo (-1 : ℝ) 1, √(1 - t ^ 2) * h t * P t| ≤
        Real.pi / 2 * (0.85 * (mh * (k * (Q₁ * Q₂) / max Q₁ Q₂ ^ 2 * G))) := by
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have hG := (abs_nonneg _).trans (d.boundP 0 h0)
  have hg := (abs_nonneg _).trans (d.boundg 0 h0)
  have hh := (abs_nonneg _).trans (d.boundh 0 h0)
  have hQ : 0 ≤ k * (Q₁ * Q₂) / max Q₁ Q₂ ^ 2 * G :=
    mul_nonneg (div_nonneg (mul_nonneg d.hk (mul_pos d.hQ₁ d.hQ₂).le) (sq_nonneg _)) hG
  have dP : ∀ t ∈ Ioo (0 : ℝ) 1, |P t - P (-t)| ≤
      4 * (k * (Q₁ * Q₂) / max Q₁ Q₂ ^ 2 * G) * t := fun t ht =>
    (d.diffP t ht).trans_eq (by ring)
  have o1 := abs_integral_odd_le d.measP d.measg d.oddg d.boundP dP d.boundg
  have o2 := abs_integral_odd_le d.measP d.meash d.oddh d.boundP dP d.boundh
  refine ⟨hG, hg, hh, (abs_nonneg _).trans (d.boundr 0 h0), ⟨o1.1, o1.2.trans ?_⟩, o2.1,
    o2.2.trans ?_⟩
  · exact (le_of_eq (by ring)).trans (third_const (mul_nonneg hg hQ))
  · exact (le_of_eq (by ring)).trans (third_const (mul_nonneg hh hQ))

end Pair

/-- Part A3. -/
theorem partPairFree : PartPairFree := by
  intro Q₁ Q₂ G k mg mh W a b P g h r d ha hb
  obtain ⟨hG, hg, hh, hW, ⟨i1, o1⟩, i2, o2⟩ := odd_parts d
  have hM : 0 < max Q₁ Q₂ := lt_max_of_lt_left d.hQ₁
  have hu := mul_pos d.hQ₁ d.hQ₂
  have mP := d.measP
  have mr := d.measr
  have b3 : ∀ t ∈ Ioo (-1 : ℝ) 1, |√(1 - t ^ 2) * r t * P t| ≤ √(1 - t ^ 2) * (W * G) :=
    fun t ht => by
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (d.boundr t ht) (d.boundP t ht) (abs_nonneg _) hW)
        (Real.sqrt_nonneg _)
  have i3 : IntegrableOn (fun t => √(1 - t ^ 2) * r t * P t) (Ioo (-1) 1) :=
    integrable_of_le (by fun_prop) (integrable_sqrt.mul_const _) b3
  have o3 := abs_integral_le (integrable_sqrt.mul_const (W * G)) b3
  rw [integral_mul_const, integral_sqrt] at o3
  have e : ∫ t in Ioo (-1 : ℝ) 1, √(1 - t ^ 2) * (a * g t * Q₂ ^ 2 + b * h t * Q₁ ^ 2 + r t) * P t =
      a * Q₂ ^ 2 * (∫ t in Ioo (-1 : ℝ) 1, √(1 - t ^ 2) * g t * P t) +
        b * Q₁ ^ 2 * (∫ t in Ioo (-1 : ℝ) 1, √(1 - t ^ 2) * h t * P t) +
        ∫ t in Ioo (-1 : ℝ) 1, √(1 - t ^ 2) * r t * P t := by
    have j1 := i1.const_mul (a * Q₂ ^ 2)
    have j2 := i2.const_mul (b * Q₁ ^ 2)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add j1 j2,
      ← integral_add (by exact j1.add j2) i3]
    exact integral_congr_ae (.of_forall fun t => by ring)
  have q1 : Q₁ ^ 2 ≤ max Q₁ Q₂ ^ 2 := pow_le_pow_left₀ d.hQ₁.le (le_max_left _ _) 2
  have q2 : Q₂ ^ 2 ≤ max Q₁ Q₂ ^ 2 := pow_le_pow_left₀ d.hQ₂.le (le_max_right _ _) 2
  -- the factor `Q²` of an odd part is absorbed by the denominator
  have key {c m Q I : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (hQ : Q ^ 2 ≤ max Q₁ Q₂ ^ 2)
      (hI : |I| ≤ Real.pi / 2 * (0.85 * (m * (k * (Q₁ * Q₂) / max Q₁ Q₂ ^ 2 * G)))) :
      |c * Q ^ 2 * I| ≤ Real.pi / 2 * (G * (0.85 * k * (Q₁ * Q₂) * (c * m))) := by
    have hk := d.hk
    have hpi := Real.pi_pos
    rw [abs_mul, abs_of_nonneg (mul_nonneg hc (sq_nonneg Q))]
    calc c * Q ^ 2 * |I| ≤ c * max Q₁ Q₂ ^ 2 *
          (Real.pi / 2 * (0.85 * (m * (k * (Q₁ * Q₂) / max Q₁ Q₂ ^ 2 * G)))) := by gcongr
      _ = _ := by field_simp
  rw [e]
  refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add (key ha hg q2 o1) (key hb hh q1 o2))
    o3).trans_eq ?_)
  ring

/-- Part A2. -/
theorem partPair : PartPair := by
  intro Q₁ Q₂ G k mg mh W a b P g h r d ha hb
  obtain ⟨hG, hg, hh, hW, ⟨i1, o1⟩, i2, o2⟩ := odd_parts d
  have h1 := d.hQ₁
  have h2 := d.hQ₂
  have hM : 0 < max Q₁ Q₂ := lt_max_of_lt_left h1
  have hu := mul_pos h1 h2
  have mP := d.measP
  have mg' := d.measg
  have mh' := d.meash
  have mr := d.measr
  obtain ⟨iA, vA⟩ := integral_sqrt_div_thirdSq h1 h2
  let R : ℝ → ℝ := fun t => (r t - a * g t * (Q₁ ^ 2 + 2 * (Q₁ * Q₂) * t) -
    b * h t * (Q₂ ^ 2 + 2 * (Q₁ * Q₂) * t)) * P t * (√(1 - t ^ 2) / thirdSq Q₁ Q₂ t)
  let C : ℝ := (W + a * mg * (Q₁ ^ 2 + 2 * (Q₁ * Q₂)) + b * mh * (Q₂ ^ 2 + 2 * (Q₁ * Q₂))) * G
  have hlin {Q t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
      |Q ^ 2 + 2 * (Q₁ * Q₂) * t| ≤ Q ^ 2 + 2 * (Q₁ * Q₂) :=
    abs_le.2 ⟨by nlinarith [ht.1, sq_nonneg Q], by nlinarith [ht.2]⟩
  have b3 : ∀ t ∈ Ioo (-1 : ℝ) 1, |R t| ≤ C * (√(1 - t ^ 2) / thirdSq Q₁ Q₂ t) := fun t ht => by
    have hS := thirdSq_pos_of h1 h2 ht.1
    have k1 : |a * g t * (Q₁ ^ 2 + 2 * (Q₁ * Q₂) * t)| ≤ a * mg * (Q₁ ^ 2 + 2 * (Q₁ * Q₂)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (d.boundg t ht) ha) (hlin ht) (abs_nonneg _)
        (mul_nonneg ha hg)
    have k2 : |b * h t * (Q₂ ^ 2 + 2 * (Q₁ * Q₂) * t)| ≤ b * mh * (Q₂ ^ 2 + 2 * (Q₁ * Q₂)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hb]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (d.boundh t ht) hb) (hlin ht) (abs_nonneg _)
        (mul_nonneg hb hh)
    have k3 := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add (d.boundr t ht) k1)) k2)
    rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hS.le)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul k3 (d.boundP t ht) (abs_nonneg _) (by positivity))
      (div_nonneg (Real.sqrt_nonneg _) hS.le)
  have mR : Measurable R := by
    have : Measurable fun t => thirdSq Q₁ Q₂ t := by unfold thirdSq; fun_prop
    fun_prop
  have i3 : IntegrableOn R (Ioo (-1) 1) := integrable_of_le mR (iA.const_mul C) b3
  have o3 := abs_integral_le (iA.const_mul C) b3
  rw [integral_const_mul, vA] at o3
  have e : ∫ t in Ioo (-1 : ℝ) 1, √(1 - t ^ 2) *
      ((a * g t * Q₂ ^ 2 + b * h t * Q₁ ^ 2 + r t) / thirdSq Q₁ Q₂ t) * P t =
      a * (∫ t in Ioo (-1 : ℝ) 1, √(1 - t ^ 2) * g t * P t) +
        b * (∫ t in Ioo (-1 : ℝ) 1, √(1 - t ^ 2) * h t * P t) + ∫ t in Ioo (-1 : ℝ) 1, R t := by
    have j1 := i1.const_mul a
    have j2 := i2.const_mul b
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add j1 j2,
      ← integral_add (by exact j1.add j2) i3]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have hS := (thirdSq_pos_of h1 h2 ht.1).ne'
    dsimp only [R]
    field_simp
    unfold thirdSq
    ring
  rw [e]
  have t1 : |a * ∫ t in Ioo (-1 : ℝ) 1, √(1 - t ^ 2) * g t * P t| ≤ a * (Real.pi / 2 *
      (0.85 * (mg * (k * (Q₁ * Q₂) / max Q₁ Q₂ ^ 2 * G)))) := by
    rw [abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left o1 ha
  have t2 : |b * ∫ t in Ioo (-1 : ℝ) 1, √(1 - t ^ 2) * h t * P t| ≤ b * (Real.pi / 2 *
      (0.85 * (mh * (k * (Q₁ * Q₂) / max Q₁ Q₂ ^ 2 * G)))) := by
    rw [abs_mul, abs_of_nonneg hb]
    exact mul_le_mul_of_nonneg_left o2 hb
  refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add t1 t2) o3).trans_eq ?_)
  dsimp only [C]
  field_simp
  ring

end QED.TotalProof.Lbl

end
