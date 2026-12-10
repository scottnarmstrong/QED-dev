/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterTangentShift

/-!
# Set (e), master I₄: stability under an initial logarithmic shift

The shift is a finite polynomial in the logarithmic scale. A
uniform bound for the errors of the unshifted word values therefore
gives a polynomially weighted error after the shift.
-/

@[expose] public section

open Real

namespace QED.ThreeLoopE

variable {α : Type*} [DecidableEq α]

private theorem i4_outer_tangent_value_abs_le (a : α) (c : ℝ) (w : List α) :
    |i4OuterTangentValue a c w| ≤ (1 + |c|) ^ w.length := by
  unfold i4OuterTangentValue
  split
  · rw [abs_div, abs_pow, Nat.abs_cast]
    have hn : (1 : ℝ) ≤ (w.length.factorial : ℝ) :=
      Nat.one_le_cast.mpr (Nat.factorial_pos _)
    exact (div_le_self (pow_nonneg (abs_nonneg c) w.length) hn).trans
      (pow_le_pow_left₀ (abs_nonneg c) (by linarith) _)
  · rw [abs_zero]
    positivity

theorem i4_outer_word_shift_difference_le (F G : List α → ℝ → ℝ)
    (a : α) (c x : ℝ) {E : ℝ} (hE : 0 ≤ E)
    (h : ∀ u, |F u x - G u x| ≤ E) (v w : List α) :
    |i4OuterWordShift F a c v w x - i4OuterWordShift G a c v w x| ≤
      ((w.length : ℝ) + 1) * (1 + |c|) ^ w.length * E := by
  induction w generalizing v with
  | nil => simpa only [i4OuterWordShift, List.length_nil, Nat.cast_zero, zero_add,
      pow_zero, one_mul] using h v
  | cons d w ih =>
    let V := i4OuterTangentValue a c (d :: w)
    let T := i4OuterWordShift F a c (v ++ [d]) w x
    let U := i4OuterWordShift G a c (v ++ [d]) w x
    let B := 1 + |c|
    have hB : 1 ≤ B := le_add_of_nonneg_right (abs_nonneg _)
    change |V * F v x + T - (V * G v x + U)| ≤ _
    rw [show V * F v x + T - (V * G v x + U) = V * (F v x - G v x) + (T - U) by ring]
    have hpow : B ^ w.length ≤ B ^ (w.length + 1) := pow_le_pow_right₀ hB (Nat.le_succ _)
    have hV : |V| ≤ B ^ (w.length + 1) := i4_outer_tangent_value_abs_le a c (d :: w)
    calc
      _ ≤ |V| * |F v x - G v x| + |T - U| := by
        simpa only [abs_mul] using abs_add_le (V * (F v x - G v x)) (T - U)
      _ ≤ B ^ (w.length + 1) * E +
          ((w.length : ℝ) + 1) * B ^ w.length * E :=
        add_le_add (mul_le_mul hV (h v) (abs_nonneg _) (pow_nonneg (zero_le_one.trans hB) _))
          (ih (v ++ [d]))
      _ ≤ B ^ (w.length + 1) * E +
          ((w.length : ℝ) + 1) * B ^ (w.length + 1) * E :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow (by positivity)) hE)
      _ = _ := by
        simp only [List.length_cons, Nat.cast_succ, B]
        ring

end QED.ThreeLoopE

end
