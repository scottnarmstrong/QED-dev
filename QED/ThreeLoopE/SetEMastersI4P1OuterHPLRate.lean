/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPLRegular
import QED.Polylog.ExtraIntegrals
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Set (e), master I₄: the harmonic endpoint remainder at one

A convergent word's deviation from its value at one vanishes after
multiplication by any fixed power of the endpoint logarithm.
-/

public section

open Set Real Filter Topology QED.Polylog QED.Polylog.HPL

namespace QED.ThreeLoopE

open Letter

theorem i4_tendsto_rpow_mul_log_pow (r : ℝ) (hr : 0 < r) (n : ℕ) :
    Tendsto (fun t : ℝ => t ^ r * log t ^ n) (𝓝[>] 0) (𝓝 0) := by
  cases n with
  | zero => simpa only [pow_zero, mul_one] using tendsto_rpow_nhdsGT_zero hr
  | succ n =>
    have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have h := (tendsto_log_mul_rpow_nhdsGT_zero (div_pos hr hn)).pow (n + 1)
    rw [zero_pow (Nat.succ_ne_zero n)] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [mul_pow, ← rpow_natCast (t ^ _), ← rpow_mul ht.le, div_mul_cancel₀ _ hn.ne']
    ring

private theorem i4_outer_hpl_remainder_sqrt {a : Letter} (ha : a ≠ one) (w : List Letter) :
    Tendsto (fun x => (hpl (a :: w) x - hpl (a :: w) 1) / (1 - x) ^ (1 / 2 : ℝ))
      (𝓝[<] 1) (𝓝 0) := by
  let d : ℝ → ℝ := fun x => -(1 / 2) * (1 - x) ^ (-(1 / 2) : ℝ)
  have he : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Ioo (1 / 2) 1 :=
    Ioo_mem_nhdsLT (by norm_num)
  have he' : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Ioo 0 1 :=
    he.mono (Ioo_subset_Ioo (by norm_num) le_rfl)
  have hD₁ : ∀ᶠ x in 𝓝[<] 1,
      HasDerivAt (fun x => hpl (a :: w) x - hpl (a :: w) 1) (a.kernel x * hpl w x) x := by
    filter_upwards [he'] with x hx
    exact (hasDerivAt_hpl_cons a w hx).sub_const _
  have hD₂ : ∀ᶠ x in 𝓝[<] 1, HasDerivAt (fun x => (1 - x) ^ (1 / 2 : ℝ)) (d x) x := by
    filter_upwards [he] with x hx
    have h := ((hasDerivAt_id' x).const_sub 1).rpow_const
      (p := (1 / 2 : ℝ)) (Or.inl (sub_pos.mpr hx.2).ne')
    norm_num [d] at h ⊢
    exact h
  have hd0 : ∀ᶠ x in 𝓝[<] 1, d x ≠ 0 := by
    filter_upwards [he] with x hx
    exact mul_ne_zero (by norm_num) (rpow_pos_of_pos (sub_pos.mpr hx.2) _).ne'
  have hroot := (tendsto_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 2)).comp
    tendsto_one_sub_nhdsLT_one
  have hF := (tendsto_hpl_one ha w).sub_const (hpl (a :: w) 1)
  have hRat : Tendsto (fun x => a.kernel x * hpl w x / d x) (𝓝[<] 1) (𝓝 0) := by
    obtain ⟨C, hC, hB⟩ := abs_hpl_le_one_sub_rpow w (ε := 1 / 4) (by norm_num)
    have hSmall := ((tendsto_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_one_sub_nhdsLT_one).const_mul (4 * C)
    rw [mul_zero] at hSmall
    refine squeeze_zero_norm' ?_ hSmall
    filter_upwards [he] with x hx
    have hp := sub_pos.mpr hx.2
    have heq : |d x|⁻¹ = 2 * (1 - x) ^ (1 / 2 : ℝ) := by
      dsimp only [d]
      rw [abs_mul, abs_of_pos (rpow_pos_of_pos hp _), mul_inv_rev, ← rpow_neg hp.le]
      norm_num
      ring
    simp only [Real.norm_eq_abs, abs_div, abs_mul]
    rw [div_eq_mul_inv, heq]
    calc
      |a.kernel x| * |hpl w x| * (2 * (1 - x) ^ (1 / 2 : ℝ)) ≤
          2 * (C * (1 - x) ^ (-(1 / 4) : ℝ)) * (2 * (1 - x) ^ (1 / 2 : ℝ)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (abs_kernel_le_two ha ⟨hx.1.le, hx.2⟩) (hB x ⟨hx.1.le, hx.2⟩)
            (abs_nonneg _) (by norm_num)) (by positivity)
      _ = 4 * C * (1 - x) ^ (1 / 4 : ℝ) := by
        rw [show -(1 / 4 : ℝ) = 1 / 4 - 1 / 2 by norm_num,
          rpow_sub hp, div_eq_mul_inv]
        field_simp [rpow_pos_of_pos hp (1 / 2 : ℝ) |>.ne']
        ring
  exact HasDerivAt.lhopital_zero_nhdsLT hD₁ hD₂ hd0
    (by simpa only [sub_self] using hF) hroot hRat

theorem i4_outer_hpl_remainder_one {w : List Letter} (hw : w.head? ≠ some one) (n : ℕ) :
    Tendsto (fun x => (hpl w x - hpl w 1) * log (1 - x) ^ n) (𝓝[<] 1) (𝓝 0) := by
  cases w with
  | nil => simp [hpl_nil]
  | cons a w =>
    have ha : a ≠ one := by simpa using hw
    have h := (i4_outer_hpl_remainder_sqrt ha w).mul
      ((i4_tendsto_rpow_mul_log_pow (1 / 2) (by norm_num) n).comp tendsto_one_sub_nhdsLT_one)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < 1)
    simp only [Function.comp_apply]
    have h0 := (rpow_pos_of_pos (sub_pos.mpr hx) (1 / 2 : ℝ)).ne'
    rw [← mul_assoc, div_mul_cancel₀ _ h0]

end QED.ThreeLoopE

end
