/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterRegularCompose

/-!
# Set (e), master I₄: propagating word errors across a cut

The finite Chen sum controls how initial-value errors and regular
kernel errors combine across an intermediate cut.
-/

@[expose] public section

open Real

namespace QED.ThreeLoopE

variable {α : Type*}

private theorem i4_outer_cut_mul_error {a b c d A B C D : ℝ} (_hA : 0 ≤ A) (hC : 0 ≤ C)
    (ha : |a - b| ≤ D) (hb : |b| ≤ C) (hc : |c| ≤ A) (hd : |c - d| ≤ B) :
    |a * c - b * d| ≤ D * A + C * B := by
  rw [show a * c - b * d = (a - b) * c + b * (c - d) by ring]
  exact ((abs_add_le ..).trans (by
    simp only [abs_mul]
    exact add_le_add (mul_le_mul ha hc (abs_nonneg _) (by linarith [abs_nonneg (a - b)]))
      (mul_le_mul hb hd (abs_nonneg _) hC)))

theorem i4_outer_regular_compose_error {K L : α → ℝ → ℝ} {c x : ℝ}
    (G H : List α → ℝ) (v w : List α) {A B C D : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hG : ∀ u, u.length ≤ v.length + w.length → |G u| ≤ A)
    (hGH : ∀ u, u.length ≤ v.length + w.length → |G u - H u| ≤ B)
    (hL : ∀ u, u.length ≤ v.length + w.length → |i4OuterRegularWord L c u x| ≤ C)
    (hKL : ∀ u, u.length ≤ v.length + w.length →
      |i4OuterRegularWord K c u x - i4OuterRegularWord L c u x| ≤ D) :
    |i4OuterRegularCompose K c G v w x - i4OuterRegularCompose L c H v w x| ≤
      ((w.length : ℝ) + 1) * (D * A + C * B) := by
  induction w generalizing v with
  | nil =>
    simp only [i4OuterRegularCompose, List.length_nil, Nat.cast_zero, zero_add, one_mul]
    exact i4_outer_cut_mul_error hA hC (hKL v (Nat.le_add_right ..))
      (hL v (Nat.le_add_right ..)) (hG [] (Nat.zero_le _)) (hGH [] (Nat.zero_le _))
  | cons e w ih =>
    let f := i4OuterRegularWord K c v x * G (e :: w)
    let g := i4OuterRegularWord L c v x * H (e :: w)
    let p := i4OuterRegularCompose K c G (v ++ [e]) w x
    let q := i4OuterRegularCompose L c H (v ++ [e]) w x
    have hu : (v ++ [e]).length + w.length = v.length + (e :: w).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    have h₀ : |f - g| ≤ D * A + C * B :=
      i4_outer_cut_mul_error hA hC (hKL v (Nat.le_add_right ..))
        (hL v (Nat.le_add_right ..)) (hG (e :: w) (Nat.le_add_left ..))
        (hGH (e :: w) (Nat.le_add_left ..))
    have h₁ : |p - q| ≤ ((w.length : ℝ) + 1) * (D * A + C * B) :=
      ih (v ++ [e]) (by simpa only [hu] using hG) (by simpa only [hu] using hGH)
        (by simpa only [hu] using hL) (by simpa only [hu] using hKL)
    change |f + p - (g + q)| ≤ _
    rw [show f + p - (g + q) = (f - g) + (p - q) by ring]
    calc
      _ ≤ |f - g| + |p - q| := abs_add_le ..
      _ ≤ D * A + C * B + ((w.length : ℝ) + 1) * (D * A + C * B) := add_le_add h₀ h₁
      _ = _ := by simp only [List.length_cons, Nat.cast_succ]; ring

end QED.ThreeLoopE

end
