/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.BoundRoot
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The remainder of the electron angle as an integral

`angleRemainder a z t = a ∫₀¹ v² (4 t² - 1 - 2 t z v) / (1 - 2 t z v + z² v²) dv`. If the
denominator is at least `κ (1 - |z| v)²`, the remainder is at most
`|a| (4 |t|² + 1 + 2 |t|) / (κ (1 - |z|))`. For a real cosine the sharper bound `|a| / (1 - |z|)`
holds.
-/

@[expose] public section

open Complex MeasureTheory

namespace QED.FourLoop.SetFourA.Num.Bound

/-- The angle remainder with prefactor `a`. -/
noncomputable def angleRemainder (a z t : ℂ) : ℂ :=
  a * ∫ v in (0 : ℝ)..1, (v : ℂ) ^ 2 * (4 * t ^ 2 - 1 - 2 * t * z * v) /
    (1 - 2 * t * z * v + z ^ 2 * (v : ℂ) ^ 2)

theorem one_sub_mul_pos {q v : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 - q * v := by nlinarith [hv.1, hv.2]

theorem integral_inv_one_sub_sq {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    IntervalIntegrable (fun v ↦ 1 / (1 - q * v) ^ 2) volume 0 1 ∧
      ∫ v in (0 : ℝ)..1, 1 / (1 - q * v) ^ 2 = 1 / (1 - q) := by
  have hint : IntervalIntegrable (fun v ↦ 1 / (1 - q * v) ^ 2) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    refine continuousOn_const.div (by fun_prop) fun v hv ↦ ?_
    exact pow_ne_zero 2 (one_sub_mul_pos hq₀ hq₁ hv).ne'
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v ↦ v / (1 - q * v)) ?_ hint]
  · simp
  · intro v hv
    rw [Set.uIcc_of_le zero_le_one] at hv
    have h := (one_sub_mul_pos hq₀ hq₁ hv).ne'
    have := (hasDerivAt_id v).div (((hasDerivAt_id v).const_mul q).const_sub 1) h
    refine this.congr_deriv ?_
    simp only [id]
    field_simp
    ring

theorem integral_cubic_quotient {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    IntervalIntegrable (fun v ↦ v ^ 2 * (3 - 2 * (q * v)) / (1 - q * v) ^ 2) volume 0 1 ∧
      ∫ v in (0 : ℝ)..1, v ^ 2 * (3 - 2 * (q * v)) / (1 - q * v) ^ 2 = 1 / (1 - q) := by
  have hint : IntervalIntegrable (fun v ↦ v ^ 2 * (3 - 2 * (q * v)) / (1 - q * v) ^ 2)
      volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun v hv ↦ ?_
    exact pow_ne_zero 2 (one_sub_mul_pos hq₀ hq₁ hv).ne'
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v ↦ v ^ 3 / (1 - q * v)) ?_ hint]
  · simp
  · intro v hv
    rw [Set.uIcc_of_le zero_le_one] at hv
    have h := (one_sub_mul_pos hq₀ hq₁ hv).ne'
    have := (HasDerivAt.fun_pow (hasDerivAt_id' v) 3).div
      (((hasDerivAt_id v).const_mul q).const_sub 1) h
    refine this.congr_deriv ?_
    simp only [id]
    field_simp
    ring

/-- The remainder from a lower bound of the denominator. -/
theorem norm_angleRemainder_le {a z t : ℂ} {κ T : ℝ} (hκ : 0 < κ) (hz : ‖z‖ < 1) (ht : ‖t‖ ≤ T)
    (hD : ∀ v ∈ Set.Icc (0 : ℝ) 1,
      κ * (1 - ‖z‖ * v) ^ 2 ≤ ‖1 - 2 * t * z * v + z ^ 2 * (v : ℂ) ^ 2‖) :
    ‖angleRemainder a z t‖ ≤ ‖a‖ * ((4 * T ^ 2 + 1 + 2 * T) / (κ * (1 - ‖z‖))) := by
  have hT : 0 ≤ T := (norm_nonneg t).trans ht
  rw [angleRemainder, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg a)
  obtain ⟨hint, hval⟩ := integral_inv_one_sub_sq (norm_nonneg z) hz
  have := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := 0) (b := 1)
    (f := fun v : ℝ ↦ (v : ℂ) ^ 2 * (4 * t ^ 2 - 1 - 2 * t * z * v) /
      (1 - 2 * t * z * v + z ^ 2 * (v : ℂ) ^ 2))
    (g := fun v ↦ (4 * T ^ 2 + 1 + 2 * T) / κ * (1 / (1 - ‖z‖ * v) ^ 2)) zero_le_one ?_
    (hint.const_mul _)
  · rw [intervalIntegral.integral_const_mul, hval] at this
    refine this.trans_eq ?_
    rw [div_mul_div_comm, mul_one]
  · refine Filter.Eventually.of_forall fun v hv ↦ ?_
    have hv' : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hv.1.le, hv.2⟩
    have h1 := one_sub_mul_pos (norm_nonneg z) hz hv'
    have hn : ‖(v : ℂ) ^ 2 * (4 * t ^ 2 - 1 - 2 * t * z * v)‖ ≤ 4 * T ^ 2 + 1 + 2 * T := by
      have a₁ : ‖(v : ℂ) ^ 2‖ ≤ 1 := by
        rw [norm_pow, norm_real, Real.norm_of_nonneg hv'.1]
        exact pow_le_one₀ hv'.1 hv'.2
      have a₂ : ‖4 * t ^ 2 - 1 - 2 * t * z * v‖ ≤ 4 * T ^ 2 + 1 + 2 * T := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
        · rw [norm_mul, norm_pow, norm_one]
          norm_num
          gcongr
        · rw [norm_mul, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hv'.1]
          norm_num
          have hv0 := hv'.1
          have hv1 := hv'.2
          calc 2 * ‖t‖ * ‖z‖ * v ≤ 2 * T * 1 * 1 := by gcongr
            _ = 2 * T := by ring
      rw [norm_mul]
      calc _ ≤ 1 * (4 * T ^ 2 + 1 + 2 * T) := by gcongr
        _ = _ := one_mul _
    rw [norm_div, div_mul_div_comm, mul_one]
    exact div_le_div₀ (by positivity) hn (by positivity) (hD v hv')

/-- For a cosine `cos α` the denominator is a product of two linear factors. -/
theorem real_le_norm_denominator {x : ℂ} (hx : ‖x‖ < 1) (α : ℝ) :
    (1 - ‖x‖) ^ 2 ≤ ‖1 - 2 * (Real.cos α : ℂ) * x + x ^ 2‖ ∧
      ‖(4 * (Real.cos α : ℂ) ^ 2 - 1 - 2 * Real.cos α * x) /
        (1 - 2 * (Real.cos α : ℂ) * x + x ^ 2)‖ ≤ (3 - 2 * ‖x‖) / (1 - ‖x‖) ^ 2 := by
  set a := exp (α * I) with ha
  set b := exp (((-α : ℝ) : ℂ) * I) with hb
  have na : ‖a‖ = 1 := norm_exp_ofReal_mul_I _
  have nb : ‖b‖ = 1 := norm_exp_ofReal_mul_I _
  have hab : a * b = 1 := by rw [ha, hb, ← exp_add]; simp
  have hc : 2 * (Real.cos α : ℂ) = a + b := by
    rw [ha, hb, ofReal_cos, ofReal_neg, two_cos]
  have hp : 0 < 1 - ‖x‖ := by linarith
  have n₁ : 1 - ‖x‖ ≤ ‖1 - x * a‖ := by
    have := norm_sub_norm_le 1 (x * a)
    rwa [norm_mul, na, mul_one, norm_one] at this
  have n₂ : 1 - ‖x‖ ≤ ‖1 - x * b‖ := by
    have := norm_sub_norm_le 1 (x * b)
    rwa [norm_mul, nb, mul_one, norm_one] at this
  have z₁ : 1 - x * a ≠ 0 := norm_pos_iff.1 (hp.trans_le n₁)
  have z₂ : 1 - x * b ≠ 0 := norm_pos_iff.1 (hp.trans_le n₂)
  have hD : 1 - 2 * (Real.cos α : ℂ) * x + x ^ 2 = (1 - x * a) * (1 - x * b) := by
    rw [hc]
    linear_combination -x ^ 2 * hab
  constructor
  · rw [hD, norm_mul, sq]
    gcongr
  · have e : (4 * (Real.cos α : ℂ) ^ 2 - 1 - 2 * Real.cos α * x) /
        (1 - 2 * (Real.cos α : ℂ) * x + x ^ 2) =
        a ^ 2 / (1 - x * a) + 1 / (1 - x * a) + b ^ 2 / ((1 - x * a) * (1 - x * b)) := by
      rw [hD]
      have : 4 * (Real.cos α : ℂ) ^ 2 - 1 - 2 * Real.cos α * x =
          a ^ 2 + 1 + b ^ 2 - x * a - x * b := by
        have : 4 * (Real.cos α : ℂ) ^ 2 = (a + b) ^ 2 := by rw [← hc]; ring
        rw [this, hc]
        linear_combination 2 * hab
      rw [this, ← add_div, div_add_div _ _ z₁ (mul_ne_zero z₁ z₂), div_eq_div_iff
        (mul_ne_zero z₁ z₂) (mul_ne_zero z₁ (mul_ne_zero z₁ z₂))]
      linear_combination x * a * (1 - x * a) ^ 2 * (1 - x * b) * hab
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    rw [norm_div, norm_div, norm_div, norm_pow, norm_pow, na, nb, norm_one, one_pow, norm_mul]
    calc _ ≤ 1 / (1 - ‖x‖) + 1 / (1 - ‖x‖) + 1 / ((1 - ‖x‖) * (1 - ‖x‖)) := by gcongr
      _ = _ := by field_simp; ring

/-- The remainder for a real cosine. -/
theorem norm_angleRemainder_real_le {a z : ℂ} {t : ℝ} (hz : ‖z‖ < 1) (h₀ : -1 ≤ t) (h₁ : t ≤ 1) :
    ‖angleRemainder a z t‖ ≤ ‖a‖ / (1 - ‖z‖) := by
  rw [angleRemainder, norm_mul, div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg a)
  obtain ⟨hint, hval⟩ := integral_cubic_quotient (norm_nonneg z) hz
  rw [← hval]
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall fun v hv ↦ ?_) hint
  have hv' : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hv.1.le, hv.2⟩
  have hx : ‖z * (v : ℂ)‖ = ‖z‖ * v := by rw [norm_mul, norm_real, Real.norm_of_nonneg hv'.1]
  have := (real_le_norm_denominator (x := z * v)
    (by rw [hx]; linarith [one_sub_mul_pos (norm_nonneg z) hz hv']) (Real.arccos t)).2
  rw [Real.cos_arccos h₀ h₁, hx] at this
  have hn : ‖(v : ℂ) ^ 2‖ = v ^ 2 := by rw [norm_pow, norm_real, Real.norm_of_nonneg hv'.1]
  rw [mul_div_assoc, norm_mul, hn, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg v)
  convert this using 3 <;> ring

end QED.FourLoop.SetFourA.Num.Bound
