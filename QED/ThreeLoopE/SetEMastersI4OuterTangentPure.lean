/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterTangentShift
import Mathlib.Data.Nat.Choose.Sum

/-!
# Set (e), master I₄: the tangent shift on pure words

For a pure initial-root word the shift convolution is the
binomial expansion of the shifted logarithm.
-/

@[expose] public section

open Real
open scoped BigOperators

namespace QED.ThreeLoopE

variable {α : Type*} [DecidableEq α]

private theorem i4_outer_word_shift_pure_sum (F : List α → ℝ → ℝ) (a : α) (c x : ℝ)
    (hF : ∀ w, I4OuterWordZeros a w → F w x = log x ^ w.length / (w.length.factorial : ℝ))
    {v w : List α} (hv : I4OuterWordZeros a v) (hw : I4OuterWordZeros a w) :
    i4OuterWordShift F a c v w x =
      ∑ i ∈ Finset.range (w.length + 1),
        (log x ^ (v.length + i) / ((v.length + i).factorial : ℝ)) *
          (c ^ (w.length - i) / ((w.length - i).factorial : ℝ)) := by
  induction w generalizing v with
  | nil => simpa [i4OuterWordShift] using hF v hv
  | cons e w ih =>
    obtain ⟨he, hW⟩ := i4_outer_word_zeros_cons.mp hw
    have hV : I4OuterWordZeros a (v ++ [e]) := by
      intro d hd
      rw [List.mem_append, List.mem_singleton] at hd
      exact hd.elim (hv d) (fun hd => hd.trans he)
    rw [i4OuterWordShift]
    dsimp only
    rw [hF v hv, i4OuterTangentValue, ite_eq_left hw, ih hV hW, List.length_cons]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.add_zero, Nat.sub_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    simp only [List.length_append, List.length_singleton]
    have h₁ : v.length + 1 + i = v.length + (i + 1) := by omega
    have h₂ : w.length + 1 - (i + 1) = w.length - i := by omega
    rw [h₁, h₂]
    all_goals ring

private theorem i4_binomial_div_factorial (u c : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1),
        (u ^ i / (i.factorial : ℝ)) * (c ^ (n - i) / ((n - i).factorial : ℝ))) =
      (u + c) ^ n / (n.factorial : ℝ) := by
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  apply (eq_div_iff hn).2
  rw [Finset.sum_mul, add_pow]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hc : ((n.choose i : ℕ) : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  rw [← hc]
  have h₁ : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h₂ : ((n - i).factorial : ℝ) ≠ 0 := by exact_mod_cast (n - i).factorial_ne_zero
  field_simp [h₁, h₂]

theorem i4_outer_word_shift_of_pure (F : List α → ℝ → ℝ) (a : α) (c x : ℝ)
    (hF : ∀ w, I4OuterWordZeros a w → F w x = log x ^ w.length / (w.length.factorial : ℝ))
    {w : List α} (hw : I4OuterWordZeros a w) :
    i4OuterWordShift F a c [] w x =
      (log x + c) ^ w.length / (w.length.factorial : ℝ) := by
  rw [i4_outer_word_shift_pure_sum F a c x hF (i4_outer_word_zeros_nil a) hw]
  simpa only [List.length_nil, zero_add] using i4_binomial_div_factorial (log x) c w.length

end QED.ThreeLoopE

end
