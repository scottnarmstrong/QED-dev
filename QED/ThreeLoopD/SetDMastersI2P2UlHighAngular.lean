/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlHighPairs

/-!
# The three high-branch angular integrals

The integrand is a linear combination of four affine logarithms.
The pair integrals give the quadratic moments by expansion.
-/

public section

open Set Real MeasureTheory QED.Polylog
open scoped Interval

namespace QED.ThreeLoopD

/-- The angular logarithm in the high branch after rationalizing the parameter. -/
@[expose] noncomputable def i2P2Ul_high_g (t x : ℝ) : ℝ :=
  log ((1-t)^2*x/((x-t)*(1-t*x)))

private theorem i2P2Ul_high_g_expand {t x : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo t 1) :
    i2P2Ul_high_g t x = (2 * log (1-t) - log t) + log x - log (x-t) - log (x-t⁻¹) := by
  have ht0 := ht.1
  have ht1 := sub_pos.mpr ht.2
  have hx0 := ht0.trans hx.1
  have hxt := sub_pos.mpr hx.1
  have htinv := (one_lt_inv₀ ht0).2 ht.2
  have he : 1 - t*x = t * (t⁻¹ - x) := by field_simp [ht0.ne']
  have hp := sub_pos.mpr (hx.2.trans htinv)
  unfold i2P2Ul_high_g
  rw [he, log_div (by positivity) (by positivity), log_mul (pow_ne_zero 2 ht1.ne') hx0.ne',
    log_mul hxt.ne' (mul_ne_zero ht0.ne' hp.ne'), log_mul ht0.ne' hp.ne', log_pow,
    show log (t⁻¹-x) = log (x-t⁻¹) by rw [← log_neg_eq_log (x-t⁻¹), neg_sub] ]
  push_cast
  ring

private theorem i2P2Ul_high_log_lint (a t : ℝ) :
    IntervalIntegrable (fun x => log (x-a)) volume t 1 := by
  simpa only [sub_add_cancel] using
    (intervalIntegral.intervalIntegrable_log' (a := t-a) (b := 1-a)).comp_sub_right a

private theorem i2P2Ul_high_log_endpoint {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    log (1 - t⁻¹) = log (1-t) - log t ∧
      log (t - t⁻¹) = log (1-t) + log (1+t) - log t := by
  have ht0 := ht.1.ne'
  have ht1 := (sub_pos.mpr ht.2).ne'
  have ht2 : 1+t ≠ 0 := by linarith [ht.1]
  constructor
  · rw [← log_neg_eq_log (1-t⁻¹), neg_sub,
      show t⁻¹ - 1 = (1-t)/t by field_simp [ht0], log_div ht1 ht0]
  · rw [← log_neg_eq_log (t-t⁻¹), neg_sub]
    have he : t⁻¹ - t = ((1-t)*(1+t))/t := by field_simp [ht0]; ring
    rw [he, log_div (mul_ne_zero ht1 ht2) ht0, log_mul ht1 ht2]

/-- Closed form of the angular first moment. -/
@[expose] noncomputable def i2P2Ul_highAngularOne (t : ℝ) : ℝ :=
  let L := log t
  let N := log (1+t)
  ((t⁻¹) * ((-1 * L * (t ^ 2)) + (N * ((t ^ 2) + -1)) + (-1 * (t ^ 2)) + t))

theorem integral_i2P2Ul_high_g {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (∫ x in t..1, i2P2Ul_high_g t x) = i2P2Ul_highAngularOne t := by
  have ht0 := ht.1
  have ht1 := ht.2
  have hi : 1 < t⁻¹ := (one_lt_inv₀ ht0).2 ht1
  let C := 2 * log (1-t) - log t
  let fZero (x : ℝ) := log (x-0)
  let fSelf (x : ℝ) := log (x-t)
  let fInv (x : ℝ) := log (x-(t⁻¹))
  let B0 (x : ℝ) := fZero x
  let B1 (x : ℝ) := fSelf x
  let B2 (x : ℝ) := fInv x
  let B3 (_ : ℝ) : ℝ := 1
  have h0 : IntervalIntegrable B0 volume t 1 := i2P2Ul_high_log_lint 0 t
  have hC0 := h0.const_mul 1
  have hS0 := hC0
  have h1 : IntervalIntegrable B1 volume t 1 := i2P2Ul_high_log_lint t t
  have hC1 := h1.const_mul (-1)
  have hS1 := hS0.add hC1
  have h2 : IntervalIntegrable B2 volume t 1 := i2P2Ul_high_log_lint (t⁻¹) t
  have hC2 := h2.const_mul (-1)
  have hS2 := hS1.add hC2
  have h3 : IntervalIntegrable B3 volume t 1 := intervalIntegrable_const
  have hC3 := h3.const_mul (C)
  have hS3 := hS2.add hC3
  have heq (x : ℝ) (hx : x ∈ Ioo t 1) :
      i2P2Ul_high_g t x =
        1 * B0 x + (-1) * B1 x + (-1) * B2 x + (C) * B3 x := by
    rw [i2P2Ul_high_g_expand ht hx]
    simp only [C, fZero, fSelf, fInv, B0, B1, B2, B3, sub_zero]
    ring
  rw [intervalIntegral.integral_congr_Ioo_of_le ht1.le heq]
  rw [intervalIntegral.integral_add hS2 hC3]
  rw [intervalIntegral.integral_add hS1 hC2]
  rw [intervalIntegral.integral_add hS0 hC1]
  simp only [intervalIntegral.integral_const_mul]
  have v0 := integral_i2P2Ul_log_affine 0 t 1
  have v1 := integral_i2P2Ul_log_affine t t 1
  have v2 := integral_i2P2Ul_log_affine (t⁻¹) t 1
  have v3 := intervalIntegral.integral_const (a := t) (b := 1) (c := (1 : ℝ))
  simp only [B0, B1, B2, B3, fZero, fSelf, fInv, sub_zero]
  simp only [sub_zero] at v0
  rw [v0]
  rw [v1]
  rw [v2]
  rw [v3]
  obtain ⟨hl, hr⟩ := i2P2Ul_high_log_endpoint ht
  simp only [i2P2Ul_highAngularOne, i2P2Ul_logAffine, C,
    hl, hr, sub_zero, sub_self, zero_mul, log_one, smul_eq_mul]
  field_simp [ht0.ne']
  ring

/-- Closed form of the angular second moment. -/
@[expose] noncomputable def i2P2Ul_highAngularTwo (t : ℝ) : ℝ :=
  let L := log t
  let M := -log (1-t)
  let N := log (1+t)
  ((t⁻¹) * ((L * ((2 * M * (t ^ 2)) + (2 * M) + (2 * N * (t ^ 2)) + (-1 * 2 * N) + (-1 * 2 * (t
    ^ 2)))) + ((N ^ 2) * (2 + (-1 * 2 * (t ^ 2)))) + (N * ((2 * (t ^ 2)) + -2)) + (2 * (π^2/6) *
    (t ^ 2)) + ((Li₂ t) * ((-1 * 2 * (t ^ 2)) + -2)) + ((Li₂ (-t)) * ((-1 * 2 * (t ^ 2)) + -2))
    + (-1 * 2 * (t ^ 2)) + (2 * t)))

theorem integral_i2P2Ul_high_g_sq {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (∫ x in t..1, i2P2Ul_high_g t x ^ 2) = i2P2Ul_highAngularTwo t := by
  have ht0 := ht.1
  have ht1 := ht.2
  have hi : 1 < t⁻¹ := (one_lt_inv₀ ht0).2 ht1
  let C := 2 * log (1-t) - log t
  let fZero (x : ℝ) := log (x-0)
  let fSelf (x : ℝ) := log (x-t)
  let fInv (x : ℝ) := log (x-(t⁻¹))
  let B0 (x : ℝ) := fZero x^2
  let B1 (x : ℝ) := fZero x * fSelf x
  let B2 (x : ℝ) := fZero x * fInv x
  let B3 (x : ℝ) := fZero x
  let B4 (x : ℝ) := fSelf x^2
  let B5 (x : ℝ) := fSelf x * fInv x
  let B6 (x : ℝ) := fSelf x
  let B7 (x : ℝ) := fInv x^2
  let B8 (x : ℝ) := fInv x
  let B9 (_ : ℝ) : ℝ := 1
  have h0 : IntervalIntegrable B0 volume t 1 := intervalIntegrable_i2P2Ul_log_sq 0 t 1
  have hC0 := h0.const_mul 1
  have hS0 := hC0
  have h1 : IntervalIntegrable B1 volume t 1 := intervalIntegrable_i2P2Ul_log_pair 0 t t 1
  have hC1 := h1.const_mul (-2)
  have hS1 := hS0.add hC1
  have h2 : IntervalIntegrable B2 volume t 1 := intervalIntegrable_i2P2Ul_log_pair 0 (t⁻¹) t 1
  have hC2 := h2.const_mul (-2)
  have hS2 := hS1.add hC2
  have h3 : IntervalIntegrable B3 volume t 1 := i2P2Ul_high_log_lint 0 t
  have hC3 := h3.const_mul (2*C)
  have hS3 := hS2.add hC3
  have h4 : IntervalIntegrable B4 volume t 1 := intervalIntegrable_i2P2Ul_log_sq t t 1
  have hC4 := h4.const_mul 1
  have hS4 := hS3.add hC4
  have h5 : IntervalIntegrable B5 volume t 1 := intervalIntegrable_i2P2Ul_log_pair t (t⁻¹) t 1
  have hC5 := h5.const_mul 2
  have hS5 := hS4.add hC5
  have h6 : IntervalIntegrable B6 volume t 1 := i2P2Ul_high_log_lint t t
  have hC6 := h6.const_mul (-2*C)
  have hS6 := hS5.add hC6
  have h7 : IntervalIntegrable B7 volume t 1 := intervalIntegrable_i2P2Ul_log_sq (t⁻¹) t 1
  have hC7 := h7.const_mul 1
  have hS7 := hS6.add hC7
  have h8 : IntervalIntegrable B8 volume t 1 := i2P2Ul_high_log_lint (t⁻¹) t
  have hC8 := h8.const_mul (-2*C)
  have hS8 := hS7.add hC8
  have h9 : IntervalIntegrable B9 volume t 1 := intervalIntegrable_const
  have hC9 := h9.const_mul (C^2)
  have hS9 := hS8.add hC9
  have heq (x : ℝ) (hx : x ∈ Ioo t 1) :
      i2P2Ul_high_g t x ^ 2 =
        1 * B0 x + (-2) * B1 x + (-2) * B2 x + (2*C) * B3 x + 1 * B4 x + 2 * B5 x + (-2*C) * B6
          x + 1 * B7 x + (-2*C) * B8 x + (C^2) * B9 x := by
    rw [i2P2Ul_high_g_expand ht hx]
    simp only [C, fZero, fSelf, fInv, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, sub_zero]
    ring
  rw [intervalIntegral.integral_congr_Ioo_of_le ht1.le heq]
  rw [intervalIntegral.integral_add hS8 hC9]
  rw [intervalIntegral.integral_add hS7 hC8]
  rw [intervalIntegral.integral_add hS6 hC7]
  rw [intervalIntegral.integral_add hS5 hC6]
  rw [intervalIntegral.integral_add hS4 hC5]
  rw [intervalIntegral.integral_add hS3 hC4]
  rw [intervalIntegral.integral_add hS2 hC3]
  rw [intervalIntegral.integral_add hS1 hC2]
  rw [intervalIntegral.integral_add hS0 hC1]
  simp only [intervalIntegral.integral_const_mul]
  have v0 := integral_i2P2Ul_log_affine_sq (a := 0) ht1 (by intro h; linarith [h.1, h.2])
  have v1 := i2P2Ul_high_pair_zero_self ht

  have v2 := i2P2Ul_high_pair_zero_inv ht

  have v3 := integral_i2P2Ul_log_affine 0 t 1
  have v4 := integral_i2P2Ul_log_affine_sq (a := t) ht1 (by intro h; linarith [h.1, h.2])
  have v5 := i2P2Ul_high_pair_self_inv ht
  have v6 := integral_i2P2Ul_log_affine t t 1
  have v7 := integral_i2P2Ul_log_affine_sq (a := (t⁻¹)) ht1 (by intro h; linarith [h.1, h.2])
  have v8 := integral_i2P2Ul_log_affine (t⁻¹) t 1
  have v9 := intervalIntegral.integral_const (a := t) (b := 1) (c := (1 : ℝ))
  simp only [B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, fZero, fSelf, fInv, sub_zero]
  simp only [sub_zero] at v0
  rw [v0]
  rw [v1]
  rw [v2]
  simp only [sub_zero] at v3
  rw [v3]
  rw [v4]
  rw [v5]
  rw [v6]
  rw [v7]
  rw [v8]
  rw [v9]
  obtain ⟨hl, hr⟩ := i2P2Ul_high_log_endpoint ht
  simp only [i2P2Ul_highAngularTwo, i2P2Ul_logAffine, i2P2Ul_logAffineSq, C,
    hl, hr, sub_zero, sub_self, zero_mul, log_one, smul_eq_mul, mul_one]
  field_simp [ht0.ne']
  ring

/-- Closed form of the angular logarithmic moment. -/
@[expose] noncomputable def i2P2Ul_highAngularLog (t : ℝ) : ℝ :=
  let L := log t
  let M := -log (1-t)
  let N := log (1+t)
  (1/2 * (t⁻¹) * ((-1 * (L ^ 2) * (t ^ 2)) + (L * ((-1 * 6 * M * (t ^ 2)) + (8 * M * t) + (2 *
    M) + (2 * N * (t ^ 2)) + (-1 * 2 * N) + (-1 * 8 * (t ^ 2)))) + (M * ((8 * N * (t ^ 2)) + (-1
    * 8 * N) + (-1 * 8 * (t ^ 2)) + (8 * t))) + (N * ((6 * (t ^ 2)) + -6)) + (10 * (π^2/6) * (t
    ^ 2)) + ((Li₂ t) * ((-1 * 2 * (t ^ 2)) + (-1 * 8 * t) + -2)) + ((Li₂ (-t)) * (4 + (-1 * 8 *
    t))) + (-1 * 12 * (t ^ 2)) + (12 * t)))

theorem integral_i2P2Ul_high_g_log {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (∫ x in t..1, i2P2Ul_high_g t x * (log x - 4 * log (1 - x))) = i2P2Ul_highAngularLog t := by
  have ht0 := ht.1
  have ht1 := ht.2
  have hi : 1 < t⁻¹ := (one_lt_inv₀ ht0).2 ht1
  let C := 2 * log (1-t) - log t
  let fZero (x : ℝ) := log (x-0)
  let fSelf (x : ℝ) := log (x-t)
  let fInv (x : ℝ) := log (x-(t⁻¹))
  let fOne (x : ℝ) := log (x-1)
  let B0 (x : ℝ) := fZero x^2
  let B1 (x : ℝ) := fZero x * fSelf x
  let B2 (x : ℝ) := fZero x * fInv x
  let B3 (x : ℝ) := fZero x * fOne x
  let B4 (x : ℝ) := fZero x
  let B5 (x : ℝ) := fSelf x * fOne x
  let B6 (x : ℝ) := fInv x * fOne x
  let B7 (x : ℝ) := fOne x
  have h0 : IntervalIntegrable B0 volume t 1 := intervalIntegrable_i2P2Ul_log_sq 0 t 1
  have hC0 := h0.const_mul 1
  have hS0 := hC0
  have h1 : IntervalIntegrable B1 volume t 1 := intervalIntegrable_i2P2Ul_log_pair 0 t t 1
  have hC1 := h1.const_mul (-1)
  have hS1 := hS0.add hC1
  have h2 : IntervalIntegrable B2 volume t 1 := intervalIntegrable_i2P2Ul_log_pair 0 (t⁻¹) t 1
  have hC2 := h2.const_mul (-1)
  have hS2 := hS1.add hC2
  have h3 : IntervalIntegrable B3 volume t 1 := intervalIntegrable_i2P2Ul_log_pair 0 1 t 1
  have hC3 := h3.const_mul (-4)
  have hS3 := hS2.add hC3
  have h4 : IntervalIntegrable B4 volume t 1 := i2P2Ul_high_log_lint 0 t
  have hC4 := h4.const_mul (C)
  have hS4 := hS3.add hC4
  have h5 : IntervalIntegrable B5 volume t 1 := intervalIntegrable_i2P2Ul_log_pair t 1 t 1
  have hC5 := h5.const_mul 4
  have hS5 := hS4.add hC5
  have h6 : IntervalIntegrable B6 volume t 1 := intervalIntegrable_i2P2Ul_log_pair (t⁻¹) 1 t 1
  have hC6 := h6.const_mul 4
  have hS6 := hS5.add hC6
  have h7 : IntervalIntegrable B7 volume t 1 := i2P2Ul_high_log_lint 1 t
  have hC7 := h7.const_mul (-4*C)
  have hS7 := hS6.add hC7
  have heq (x : ℝ) (hx : x ∈ Ioo t 1) :
      i2P2Ul_high_g t x * (log x - 4 * log (1 - x)) =
        1 * B0 x + (-1) * B1 x + (-1) * B2 x + (-4) * B3 x + (C) * B4 x + 4 * B5 x + 4 * B6 x +
          (-4*C) * B7 x := by
    rw [i2P2Ul_high_g_expand ht hx]
    rw [show log (1-x) = log (x-1) by rw [← log_neg_eq_log (x-1), neg_sub] ]
    simp only [C, fZero, fSelf, fInv, fOne, B0, B1, B2, B3, B4, B5, B6, B7, sub_zero]
    ring
  rw [intervalIntegral.integral_congr_Ioo_of_le ht1.le heq]
  rw [intervalIntegral.integral_add hS6 hC7]
  rw [intervalIntegral.integral_add hS5 hC6]
  rw [intervalIntegral.integral_add hS4 hC5]
  rw [intervalIntegral.integral_add hS3 hC4]
  rw [intervalIntegral.integral_add hS2 hC3]
  rw [intervalIntegral.integral_add hS1 hC2]
  rw [intervalIntegral.integral_add hS0 hC1]
  simp only [intervalIntegral.integral_const_mul]
  have v0 := integral_i2P2Ul_log_affine_sq (a := 0) ht1 (by intro h; linarith [h.1, h.2])
  have v1 := i2P2Ul_high_pair_zero_self ht

  have v2 := i2P2Ul_high_pair_zero_inv ht

  have v3 := i2P2Ul_high_pair_zero_one ht

  have v4 := integral_i2P2Ul_log_affine 0 t 1
  have v5 := i2P2Ul_high_pair_self_one ht
  have v6 := i2P2Ul_high_pair_inv_one ht
  have v7 := integral_i2P2Ul_log_affine 1 t 1
  simp only [B0, B1, B2, B3, B4, B5, B6, B7, fZero, fSelf, fInv, fOne, sub_zero]
  simp only [sub_zero] at v0
  rw [v0]
  rw [v1]
  rw [v2]
  rw [v3]
  simp only [sub_zero] at v4
  rw [v4]
  rw [v5]
  rw [v6]
  rw [v7]
  simp only [i2P2Ul_highAngularLog, i2P2Ul_logAffine, i2P2Ul_logAffineSq, C,
    sub_zero, sub_self, zero_mul, log_one, mul_one]
  have hswap : log (t-1) = log (1-t) := by rw [← log_neg_eq_log (t-1), neg_sub]
  simp only [hswap]
  field_simp [ht0.ne']
  ring

end QED.ThreeLoopD
