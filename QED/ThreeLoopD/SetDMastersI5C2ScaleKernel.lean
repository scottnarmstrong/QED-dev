/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPLCalculus

/-!
# Logarithmic kernels in the radial parameter

The differences between outer poles factor into seven polynomials of
`s = √ξ`. Their logarithmic derivatives have an HPL bound on `(0,1)`.
-/

public section

open Set Complex QED.Polylog.HPL

namespace QED.ThreeLoopD

/-- Polynomial factors of differences between the moving poles. -/
inductive I5C2ScaleLetter where
  /-- The factor `s`. -/
  | zero
  /-- The factor `s - 1`. -/
  | one
  /-- The factor `s + 1`. -/
  | negOne
  /-- The factor `s - i`. -/
  | posI
  /-- The factor `s + i`. -/
  | negI
  /-- The factor `s² - is - 1`. -/
  | quadPos
  /-- The factor `s² + is - 1`. -/
  | quadNeg
  deriving DecidableEq

namespace I5C2ScaleLetter

/-- The factor associated with a radial letter. -/
@[expose] noncomputable def factor (a : I5C2ScaleLetter) (s : ℝ) : ℂ :=
  match a with
  | .zero => s
  | .one => (s : ℂ) - 1
  | .negOne => (s : ℂ) + 1
  | .posI => (s : ℂ) - I
  | .negI => (s : ℂ) + I
  | .quadPos => (s : ℂ) ^ 2 - I * (s : ℂ) - 1
  | .quadNeg => (s : ℂ) ^ 2 + I * (s : ℂ) - 1

/-- The derivative of the factor associated with a radial letter. -/
@[expose] noncomputable def slope (a : I5C2ScaleLetter) (s : ℝ) : ℂ :=
  match a with
  | .quadPos => 2 * (s : ℂ) - I
  | .quadNeg => 2 * (s : ℂ) + I
  | _ => 1

/-- Logarithmic derivative of the radial factor. -/
@[expose] noncomputable def kernel (a : I5C2ScaleLetter) (s : ℝ) : ℂ :=
  a.slope s / a.factor s

/-- HPL letter giving the majorant for the radial kernel. -/
@[expose] def shadow : I5C2ScaleLetter → Letter
  | .zero => .zero
  | .one => .one
  | _ => .negOne

theorem scaleShadow_eq_zero_iff (a : I5C2ScaleLetter) : a.shadow = Letter.zero ↔ a = .zero := by
  cases a <;> simp [shadow]

private theorem norm_quad_factor_lower {s : ℝ} (hs : s ∈ Ioo 0 1) :
    (1 / 2 : ℝ) ≤ ‖factor .quadPos s‖ ∧ (1 / 2 : ℝ) ≤ ‖factor .quadNeg s‖ := by
  have hreP : |(factor .quadPos s).re| = 1 - s ^ 2 := by
    rw [factor, ← ofReal_pow, sub_re, sub_re, mul_re, I_re, I_im, ofReal_im, ofReal_re,
      one_re]
    simp only [zero_mul, mul_zero, sub_zero]
    rw [abs_of_nonpos (by nlinarith [hs.1, hs.2]), neg_sub]
  have hreM : |(factor .quadNeg s).re| = 1 - s ^ 2 := by
    rw [factor, ← ofReal_pow, sub_re, add_re, mul_re, I_re, I_im, ofReal_im, ofReal_re,
      one_re]
    simp only [zero_mul, mul_zero, sub_zero, add_zero]
    rw [abs_of_nonpos (by nlinarith [hs.1, hs.2]), neg_sub]
  have himP : |(factor .quadPos s).im| = s := by
    simp only [factor, ← ofReal_pow, sub_im, mul_im, I_re, I_im, ofReal_im, ofReal_re,
      one_im, zero_mul, one_mul, zero_add, sub_zero, zero_sub, abs_neg, abs_of_pos hs.1]
  have himM : |(factor .quadNeg s).im| = s := by
    simp only [factor, ← ofReal_pow, sub_im, add_im, mul_im, I_re, I_im, ofReal_im, ofReal_re,
      one_im, zero_mul, one_mul, zero_add, sub_zero, abs_of_pos hs.1]
  rcases le_or_gt (1 / 2 : ℝ) s with h | h
  · have hP := abs_im_le_norm (factor .quadPos s)
    have hM := abs_im_le_norm (factor .quadNeg s)
    rw [himP] at hP
    rw [himM] at hM
    exact ⟨h.trans hP, h.trans hM⟩
  · have h' : (1 / 2 : ℝ) ≤ 1 - s ^ 2 := by nlinarith [hs.1, h]
    exact ⟨h'.trans (hreP ▸ abs_re_le_norm _), h'.trans (hreM ▸ abs_re_le_norm _)⟩

private theorem norm_imag_factor_lower (s : ℝ) :
    (1 : ℝ) ≤ ‖factor .posI s‖ ∧ (1 : ℝ) ≤ ‖factor .negI s‖ := by
  have hP : |(factor .posI s).im| = 1 := by simp [factor]
  have hM : |(factor .negI s).im| = 1 := by simp [factor]
  exact ⟨hP ▸ abs_im_le_norm _, hM ▸ abs_im_le_norm _⟩

theorem scaleFactor_ne_zero (a : I5C2ScaleLetter) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    a.factor s ≠ 0 := by
  cases a
  case zero => exact ofReal_ne_zero.mpr hs.1.ne'
  case one =>
    rw [factor, ← ofReal_one, ← ofReal_sub]
    exact ofReal_ne_zero.mpr (sub_ne_zero.mpr hs.2.ne)
  case negOne =>
    rw [factor, ← ofReal_one, ← ofReal_add]
    have hs0 := hs.1
    exact ofReal_ne_zero.mpr (by positivity)
  case posI => exact norm_pos_iff.mp (zero_lt_one.trans_le (norm_imag_factor_lower s).1)
  case negI => exact norm_pos_iff.mp (zero_lt_one.trans_le (norm_imag_factor_lower s).2)
  case quadPos =>
    exact norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (norm_quad_factor_lower hs).1)
  case quadNeg =>
    exact norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (norm_quad_factor_lower hs).2)

theorem continuousOn_scaleKernel (a : I5C2ScaleLetter) : ContinuousOn a.kernel (Ioo 0 1) := by
  have hf : Continuous (a.factor) := by cases a <;> unfold factor <;> fun_prop
  have hD : Continuous (a.slope) := by cases a <;> unfold slope <;> fun_prop
  exact hD.continuousOn.div hf.continuousOn (fun _ hs => scaleFactor_ne_zero a hs)

private theorem norm_slope_le_three (a : I5C2ScaleLetter) {s : ℝ}
    (hs : s ∈ Ioo 0 1) : ‖a.slope s‖ ≤ 3 := by
  have h : ‖(2 * (s : ℂ))‖ ≤ 2 := by
    rw [← ofReal_ofNat, ← ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (by norm_num) hs.1.le)]
    linarith [hs.2]
  cases a
  case quadPos => exact (norm_sub_le _ _).trans (by rw [norm_I]; linarith)
  case quadNeg => exact (norm_add_le _ _).trans (by rw [norm_I]; linarith)
  all_goals norm_num [slope]

theorem norm_scaleKernel_le (a : I5C2ScaleLetter) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    ‖a.kernel s‖ ≤ 12 * a.shadow.kernel s := by
  have hs0 := hs.1
  have hs1 := hs.2
  have hhalf : 1 / 2 ≤ (Letter.negOne.kernel s) := by
    rw [Letter.kernel_negOne, ← one_div, le_div_iff₀ (by positivity)]
    linarith
  have hi := norm_imag_factor_lower s
  have hq := norm_quad_factor_lower hs
  have h (a : I5C2ScaleLetter) (ha : a.shadow = Letter.negOne)
      (hm : 1 / 2 ≤ ‖a.factor s‖) : ‖a.kernel s‖ ≤ 12 * a.shadow.kernel s := by
    rw [kernel, norm_div, ha]
    have hpos := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hm
    calc
      _ ≤ 6 := (div_le_iff₀ hpos).2 (by linarith [norm_slope_le_three a hs])
      _ ≤ _ := by linarith
  cases a
  case zero =>
    simp only [kernel, slope, factor, shadow, one_div, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hs0.le, Letter.kernel_zero]
    exact le_mul_of_one_le_left (inv_nonneg.mpr hs0.le) (by norm_num)
  case one =>
    simp only [kernel, slope, factor, shadow, one_div, norm_inv, Letter.kernel_one]
    rw [← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hs1.le), neg_sub]
    exact le_mul_of_one_le_left (inv_nonneg.mpr (sub_nonneg.mpr hs1.le)) (by norm_num)
  case negOne =>
    apply h .negOne rfl
    rw [factor, ← ofReal_one, ← ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  case posI => exact h .posI rfl (by linarith [hi.1])
  case negI => exact h .negI rfl (by linarith [hi.2])
  case quadPos => exact h .quadPos rfl hq.1
  case quadNeg => exact h .quadNeg rfl hq.2

end I5C2ScaleLetter

end QED.ThreeLoopD
