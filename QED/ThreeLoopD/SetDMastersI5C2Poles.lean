/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPLCalculus

/-!
# Poles of the outer triangle integral

For `s = √ξ`, the outer integration in `v` has poles
`0, 1, 1/(1 - s²), -1/s², (s² - 1)/s², i/s, -i/s`.
Each kernel is bounded in norm by the corresponding real HPL kernel
times `2/(1 - s²)`.
-/

public section

open Set Complex

namespace QED.ThreeLoopD

/-- The poles arising in the variable `v` of the outer triangle integral. -/
inductive I5C2Pole where
  /-- The fixed pole at zero. -/
  | zero
  /-- The fixed pole at one. -/
  | one
  /-- The pole `1/(1 - s²)` above one. -/
  | aboveOne
  /-- The pole `-1/s²`. -/
  | negInv
  /-- The pole `(s² - 1)/s²`. -/
  | negSubInv
  /-- The pole `i/s`. -/
  | posImag
  /-- The pole `-i/s`. -/
  | negImag
  deriving DecidableEq

namespace I5C2Pole

open QED.Polylog.HPL

/-- The position of a pole at the parameter `s`. -/
@[expose] noncomputable def position (s : ℝ) : I5C2Pole → ℂ
  | zero => 0
  | one => 1
  | aboveOne => (((1 - s ^ 2)⁻¹ : ℝ) : ℂ)
  | negInv => ((-(s ^ 2)⁻¹ : ℝ) : ℂ)
  | negSubInv => (((s ^ 2 - 1) / s ^ 2 : ℝ) : ℂ)
  | posImag => I * ((s⁻¹ : ℝ) : ℂ)
  | negImag => I * ((-s⁻¹ : ℝ) : ℂ)

/-- The HPL letter whose kernel bounds this pole on the open unit interval. -/
@[expose] def shadow : I5C2Pole → Letter
  | zero => .zero
  | one | aboveOne => .one
  | negInv | negSubInv | posImag | negImag => .negOne

/-- The logarithmic kernel of a pole. -/
@[expose] noncomputable def kernel (s : ℝ) (a : I5C2Pole) (v : ℝ) : ℂ :=
  ((v : ℂ) - position s a)⁻¹

/-- A common factor in the bounds for the pole kernels. -/
@[expose] noncomputable def normFactor (s : ℝ) : ℝ := 2 / (1 - s ^ 2)

theorem shadow_eq_zero_iff (a : I5C2Pole) : a.shadow = Letter.zero ↔ a = .zero := by
  cases a <;> simp [shadow]

private theorem pos_one_sub_sq {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]

private theorem one_le_inv_one_sub_sq {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    1 ≤ (1 - s ^ 2)⁻¹ := by
  rw [← one_div, le_div_iff₀ (pos_one_sub_sq hs)]
  nlinarith

theorem normFactor_ge_two {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : 2 ≤ normFactor s := by
  unfold normFactor
  rw [le_div_iff₀ (pos_one_sub_sq hs)]
  nlinarith

private theorem norm_sub_position_lower {s v : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioo (0 : ℝ) 1) (a : I5C2Pole) :
    (match a with
      | zero => v
      | one | aboveOne => 1 - v
      | negInv | negSubInv | posImag | negImag => 1 - s ^ 2) ≤ ‖(v : ℂ) - position s a‖ := by
  have hs0 := hs.1
  have hs2 : s ^ 2 < 1 := by nlinarith [hs.2]
  have hv0 := hv.1
  have hv1 := hv.2
  have hd := pos_one_sub_sq hs
  cases a
  case zero =>
    simp [position, Complex.norm_real, Real.norm_of_nonneg hv0.le]
  case one =>
    rw [position, ← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact neg_le_abs _ |>.trans_eq' (by ring)
  case aboveOne =>
    rw [position, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h := one_le_inv_one_sub_sq hs
    exact (by linarith : 1 - v ≤ - (v - (1 - s ^ 2)⁻¹)).trans (neg_le_abs _)
  case negInv =>
    rw [position, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sub_neg_eq_add]
    have h : 1 ≤ (s ^ 2)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by positivity)]
      linarith
    exact (by nlinarith : 1 - s ^ 2 ≤ v + (s ^ 2)⁻¹).trans (le_abs_self _)
  case negSubInv =>
    rw [position, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h : 1 - s ^ 2 ≤ (1 - s ^ 2) / s ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      exact mul_le_of_le_one_right hd.le hs2.le
    exact (by rw [show (s ^ 2 - 1) / s ^ 2 = -((1 - s ^ 2) / s ^ 2) by ring]; linarith :
      1 - s ^ 2 ≤ v - (s ^ 2 - 1) / s ^ 2).trans (le_abs_self _)
  case posImag =>
    have h : 1 ≤ s⁻¹ := by rw [← one_div, le_div_iff₀ hs0]; linarith [hs.2]
    have e : |((v : ℂ) - position s .posImag).im| = s⁻¹ := by
      simp only [position, sub_im, ofReal_im, mul_im, I_re, I_im, mul_zero, one_mul, zero_add,
        zero_sub, ofReal_re, abs_neg, abs_of_nonneg (inv_nonneg.mpr hs0.le)]
    rw [← e] at h
    exact (by nlinarith : 1 - s ^ 2 ≤ 1).trans (h.trans (abs_im_le_norm _))
  case negImag =>
    have h : 1 ≤ s⁻¹ := by rw [← one_div, le_div_iff₀ hs0]; linarith [hs.2]
    have e : |((v : ℂ) - position s .negImag).im| = s⁻¹ := by
      simp only [position, sub_im, ofReal_im, mul_im, I_re, I_im, mul_zero, one_mul, zero_add,
        zero_sub, ofReal_re, neg_neg, abs_of_nonneg (inv_nonneg.mpr hs0.le)]
    rw [← e] at h
    exact (by nlinarith : 1 - s ^ 2 ≤ 1).trans (h.trans (abs_im_le_norm _))

theorem sub_position_ne_zero {s v : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioo (0 : ℝ) 1) (a : I5C2Pole) :
    (v : ℂ) - position s a ≠ 0 := by
  have h := norm_sub_position_lower hs hv a
  have hv0 := hv.1
  have hv1 : 0 < 1 - v := sub_pos.mpr hv.2
  have hs1 := pos_one_sub_sq hs
  apply norm_pos_iff.mp
  cases a
  case zero => exact hv0.trans_le h
  case one | aboveOne => exact hv1.trans_le h
  case negInv | negSubInv | posImag | negImag => exact hs1.trans_le h

theorem continuousOn_kernel {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (a : I5C2Pole) :
    ContinuousOn (kernel s a) (Ioo 0 1) := by
  unfold kernel
  exact (Complex.continuous_ofReal.sub continuous_const).continuousOn.inv₀
    (fun _ hv => sub_position_ne_zero hs hv a)

theorem norm_kernel_le {s v : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1)
    (a : I5C2Pole) : ‖kernel s a v‖ ≤ normFactor s * a.shadow.kernel v := by
  have h := norm_sub_position_lower hs hv a
  have hF := normFactor_ge_two hs
  have hF1 : 1 ≤ normFactor s := by linarith
  have hd := pos_one_sub_sq hs
  have hv0 := hv.1
  have hv1 := hv.2
  have hneg : (1 - s ^ 2)⁻¹ ≤ normFactor s * (1 + v)⁻¹ := by
    unfold normFactor
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).2
    rw [← one_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hd]
    linarith
  rw [kernel, norm_inv]
  cases a
  case zero =>
    exact (inv_anti₀ hv0 h).trans (le_mul_of_one_le_left (inv_nonneg.mpr hv0.le) hF1)
  case one | aboveOne =>
    exact (inv_anti₀ (sub_pos.mpr hv1) h).trans
      (le_mul_of_one_le_left (inv_nonneg.mpr (sub_nonneg.mpr hv1.le)) hF1)
  case negInv | negSubInv | posImag | negImag =>
    exact (inv_anti₀ hd h).trans hneg

end I5C2Pole

end QED.ThreeLoopD
