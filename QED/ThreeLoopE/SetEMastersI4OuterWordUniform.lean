/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterWord
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Set (e), master I₄: uniform bounds for reciprocal words

Near the basepoint, a uniformly bounded family of non-basepoint
kernels gives a uniform square-root bound for all words that contain
one of those kernels.
-/

@[expose] public section

open Set Real QED.Polylog.HPL

namespace QED.ThreeLoopE

variable {α β : Type*} [DecidableEq α]

theorem i4_outer_word_bound_uniform {K : β → α → ℝ → ℝ} {a : α} {U : Set β} {b : ℝ}
    (hb : b < 1)
    (hzero : ∀ u ∈ U, ∀ t, K u a t = t⁻¹)
    (hbounded : ∀ e ≠ a, ∃ M : ℝ, 0 ≤ M ∧
      ∀ u ∈ U, ∀ t ∈ Ioc (0 : ℝ) b, |K u e t| ≤ M)
    {w : List α} (hw : ¬ I4OuterWordZeros a w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ U, ∀ t ∈ Ioc (0 : ℝ) b,
      |i4OuterWord (K u) a w t| ≤ C * t ^ (1 / 2 : ℝ) := by
  induction w with
  | nil => exact (hw (i4_outer_word_zeros_nil a)).elim
  | cons e w ih =>
    have hW : ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ U, ∀ t ∈ Ioc (0 : ℝ) b,
        |K u e t * i4OuterWord (K u) a w t| ≤ C * t ^ (-(1 / 2) : ℝ) := by
      by_cases hz : I4OuterWordZeros a w
      · have he : e ≠ a := fun h => hw (i4_outer_word_zeros_cons.2 ⟨h, hz⟩)
        obtain ⟨M, hM, h⟩ := hbounded e he
        obtain ⟨D, hD, hL⟩ := abs_log_pow_le w.length (show (0 : ℝ) < 1 / 2 by norm_num)
        refine ⟨M * D, mul_nonneg hM hD, fun u hu t ht => ?_⟩
        rw [abs_mul, mul_assoc]
        apply mul_le_mul (h u hu t ht) _ (abs_nonneg _) hM
        rw [i4_outer_word_of_zeros hz, abs_div, abs_pow, Nat.abs_cast]
        exact (div_le_self (by positivity) (Nat.one_le_cast.2 (Nat.factorial_pos _))).trans
          (hL t ⟨ht.1, ht.2.trans hb.le⟩)
      · obtain ⟨C, hC, h⟩ := ih hz
        by_cases he : e = a
        · subst e
          refine ⟨C, hC, fun u hu t ht => ?_⟩
          rw [hzero u hu t, abs_mul, abs_of_pos (inv_pos.mpr ht.1)]
          calc
            t⁻¹ * |i4OuterWord (K u) a w t| ≤ t⁻¹ * (C * t ^ (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left (h u hu t ht) (inv_nonneg.mpr ht.1.le)
            _ = C * t ^ (-(1 / 2) : ℝ) := by
              rw [show -(1 / 2 : ℝ) = 1 / 2 - 1 by norm_num, rpow_sub_one ht.1.ne']
              ring
        · obtain ⟨M, hM, hK⟩ := hbounded e he
          refine ⟨M * C, mul_nonneg hM hC, fun u hu t ht => ?_⟩
          rw [abs_mul, mul_assoc]
          refine mul_le_mul (hK u hu t ht) ((h u hu t ht).trans (mul_le_mul_of_nonneg_left ?_ hC))
            (abs_nonneg _) hM
          exact rpow_le_rpow_of_exponent_ge ht.1 (ht.2.trans hb.le) (by norm_num)
    obtain ⟨C, hC, h⟩ := hW
    refine ⟨2 * C, by positivity, fun u hu t ht => ?_⟩
    have hI := abs_integral_le_of_le_rpow ht.1.le
      (show (-1 : ℝ) < -(1 / 2) by norm_num)
      (K := C) (g := fun y => K u e y * i4OuterWord (K u) a w y)
      (fun y hy => h u hu y ⟨hy.1, hy.2.trans ht.2⟩)
    simp only [i4OuterWord, ite_eq_right hw]
    norm_num at hI
    convert hI using 1
    ring

theorem i4_outer_word_bound_uniform_inv {K : β → α → ℝ → ℝ} {a : α} {U : Set β}
    {b : ℝ} (hb : b < 1)
    (hzero : ∀ u ∈ U, ∀ t, K u a t = t⁻¹)
    (hbounded : ∀ e ≠ a, ∃ M : ℝ, 0 ≤ M ∧
      ∀ u ∈ U, ∀ t ∈ Ioc (0 : ℝ) b, |K u e t| ≤ M)
    (w : List α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ U, ∀ t ∈ Ioc (0 : ℝ) b,
      |i4OuterWord (K u) a w t| ≤ C * t ^ (-(1 / 2) : ℝ) := by
  by_cases hw : I4OuterWordZeros a w
  · obtain ⟨C, hC, hL⟩ := abs_log_pow_le w.length (show (0 : ℝ) < 1 / 2 by norm_num)
    refine ⟨C, hC, fun u _ t ht => ?_⟩
    rw [i4_outer_word_of_zeros hw, abs_div, abs_pow, Nat.abs_cast]
    exact (div_le_self (by positivity) (Nat.one_le_cast.2 (Nat.factorial_pos _))).trans
      (hL t ⟨ht.1, ht.2.trans hb.le⟩)
  · obtain ⟨C, hC, h⟩ := i4_outer_word_bound_uniform hb hzero hbounded hw
    refine ⟨C, hC, fun u hu t ht => (h u hu t ht).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
    exact rpow_le_rpow_of_exponent_ge ht.1 (ht.2.trans hb.le) (by norm_num)

end QED.ThreeLoopE

end
