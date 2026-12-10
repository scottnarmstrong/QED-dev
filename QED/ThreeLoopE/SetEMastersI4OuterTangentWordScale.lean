/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterTangentRescale
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Set (e), master I₄: rescaling words on an initial segment

An affine compression of the integration coordinate rescales each
kernel and shifts the initial logarithm by the log of the scale.
This allows words on moving short segments to be compared on a
fixed interval.
-/

@[expose] public section

open Set Real Filter Topology Polynomial

namespace QED.ThreeLoopE

variable {α : Type*} [DecidableEq α]

theorem i4_outer_word_mul_scale {K : α → ℝ → ℝ} {a : α}
    (hK₀ : ∀ t, K a t = t⁻¹) (hKc : ∀ e, ContinuousOn (K e) (Ioo 0 1))
    (hKb : ∀ e ≠ a, ∀ b : ℝ, b < 1 → ∃ M : ℝ, 0 ≤ M ∧
      ∀ t ∈ Ioc (0 : ℝ) b, |K e t| ≤ M)
    {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (w : List α) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4OuterWord K a w (d * x) =
      i4OuterWordShift (i4OuterWord (fun e t => d * K e (d * t)) a) a (log d) [] w x := by
  let L : α → ℝ → ℝ := fun e t => d * K e (d * t)
  have hL₀ (t : ℝ) : L a t = t⁻¹ := by
    change d * K a (d * t) = t⁻¹
    rw [hK₀, mul_inv, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
  have hmem {t : ℝ} (ht : t ∈ Ioo 0 1) : d * t ∈ Ioo 0 1 :=
    ⟨mul_pos hd ht.1, ((mul_lt_mul_of_pos_left ht.2 hd).trans_le (by simpa using hd₁))⟩
  have hLc (e : α) : ContinuousOn (L e) (Ioo 0 1) :=
    ((hKc e).comp (continuousOn_const.mul continuousOn_id) (fun _ ht => hmem ht)).const_mul d
  have hLb e (he : e ≠ a) b (hb : b < 1) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc (0 : ℝ) b, |L e t| ≤ M := by
    have H : d * b < 1 := (mul_lt_mul_of_pos_left hb hd).trans_le (by simpa using hd₁)
    obtain ⟨M, hM, h⟩ := hKb e he (d * b) H
    refine ⟨d * M, mul_nonneg hd.le hM, fun t ht => ?_⟩
    change |d * K e (d * t)| ≤ _
    rw [abs_mul, abs_of_pos hd]
    exact mul_le_mul_of_nonneg_left
      (h _ ⟨mul_pos hd ht.1, mul_le_mul_of_nonneg_left ht.2 hd.le⟩) hd.le
  change i4OuterWord K a w (d * x) = i4OuterWordShift (i4OuterWord L a) a (log d) [] w x
  induction w generalizing x with
  | nil => rfl
  | cons e w ih =>
    by_cases hw : I4OuterWordZeros a (e :: w)
    · rw [i4_outer_word_of_zeros hw,
        i4_outer_word_shift_of_pure _ _ _ _ (fun _ h => i4_outer_word_of_zeros h x) hw,
        log_mul hd.ne' hx.1.ne', add_comm (log d)]
    · let F := i4OuterWord K a (e :: w)
      let G := i4OuterWordShift (i4OuterWord L a) a (log d) [] (e :: w)
      have hF : I4OuterLogExpansion (𝓝[>] 0) F 0 := by
        simpa only [F, ite_eq_right hw] using i4_outer_word_expansion_zero hK₀ hKc hKb (e :: w)
      have hF' : I4OuterLogExpansion (𝓝[>] 0) (fun t => F (d * t)) 0 := by
        simpa only [zero_comp, div_eq_mul_inv, inv_inv, mul_comm] using
          i4_outer_log_expansion_rescale hF (inv_pos.mpr hd)
      have hG : I4OuterLogExpansion (𝓝[>] 0) G 0 :=
        i4_outer_word_shift_nonpure_zero_expansion (fun u hu => by
          simpa only [ite_eq_right hu] using i4_outer_word_expansion_zero hL₀ hLc hLb u)
          (by simpa only [List.nil_append] using hw)
      let D (t : ℝ) := L e t * i4OuterWordShift (i4OuterWord L a) a (log d) [] w t
      refine i4_outer_eq_of_deriv_of_constant_coeff (d := D) ?_ ?_ hF' hG rfl hx
      · intro t ht
        have h := (i4_hasDerivAt_outer_word_cons hK₀ hKc hKb e w (hmem ht)).comp t
          ((hasDerivAt_id' t).const_mul d)
        refine h.congr_deriv ?_
        change K e (d * t) * i4OuterWord K a w (d * t) * (d * 1) = _
        rw [ih ht]
        simp only [D, L]
        ring
      · intro t ht
        exact i4_outer_word_shift_hasDerivAt (hasDerivAt_const t 1)
          (fun v => i4_hasDerivAt_outer_word_cons hL₀ hLc hLb e v ht) w

end QED.ThreeLoopE

end
