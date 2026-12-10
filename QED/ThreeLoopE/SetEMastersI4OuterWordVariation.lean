/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Set (e), master I₄: the moving-root variation of a reciprocal word

Deleting one letter gives a coefficient from its two neighboring
gaps. The differential in the current argument follows from a
two-root partial fraction identity. A repeated gap has zero
logarithmic derivative in this formula.
-/

@[expose] public section

open Set Filter

namespace QED.ThreeLoopE

variable {α : Type*}

/-- Logarithmic derivative of the distance between two moving roots. -/
noncomputable def i4OuterGapVariation (r v : α → ℝ) (a b : α) : ℝ :=
  (v a - v b) / (r a - r b)

private theorem i4_outer_gap_variation_symm (r v : α → ℝ) (a b : α) :
    i4OuterGapVariation r v a b = i4OuterGapVariation r v b a := by
  unfold i4OuterGapVariation
  rw [← neg_sub (v a) (v b), ← neg_sub (r a) (r b), neg_div_neg_eq]

/-- Sum over one-letter deletions when the root before the word is fixed. -/
noncomputable def i4OuterWordGapSum (l : α → α → ℝ) (s p : α)
    (F : List α → ℝ → ℝ) : List α → ℝ → ℝ
  | [] => fun _ => 0
  | a :: w => fun x => (l p a - l (w.headD s) a) * F w x +
    i4OuterWordGapSum l s a (fun u => F (a :: u)) w x

/-- Sum over one-letter deletions when the previous root is the argument of the word. -/
noncomputable def i4OuterWordVariation (r v : α → ℝ) (s : α)
    (F : List α → ℝ → ℝ) : List α → ℝ → ℝ
  | [] => fun _ => 0
  | a :: w => fun x => (-v a * (x - r a)⁻¹ - i4OuterGapVariation r v (w.headD s) a) * F w x +
    i4OuterWordGapSum (i4OuterGapVariation r v) s a (fun u => F (a :: u)) w x

private theorem i4_outer_word_gap_sum_deriv {l : α → α → ℝ} (s p : α)
    {F G : List α → ℝ → ℝ} {k x : ℝ} (h : ∀ u, HasDerivAt (F u) (k * G u x) x)
    (w : List α) :
    HasDerivAt (i4OuterWordGapSum l s p F w) (k * i4OuterWordGapSum l s p G w x) x := by
  induction w generalizing p F G with
  | nil => simpa only [i4OuterWordGapSum, mul_zero] using hasDerivAt_const x (0 : ℝ)
  | cons a w ih =>
    refine (((h w).const_mul (l p a - l (w.headD s) a)).add
      (ih a (fun u => h (a :: u)))).congr_deriv ?_
    dsimp only [i4OuterWordGapSum]
    ring

private theorem i4_outer_variation_cross {r v : α → ℝ} (hinj : Function.Injective r)
    {a b : α} {x : ℝ} (ha : x ≠ r a) (hb : x ≠ r b) :
    (-v a * (x - r a)⁻¹ - i4OuterGapVariation r v b a) * (x - r b)⁻¹ +
      (x - r a)⁻¹ * (i4OuterGapVariation r v a b + v b * (x - r b)⁻¹) = 0 := by
  by_cases h : a = b
  · subst b
    simp [i4OuterGapVariation]
    ring
  · have h₀ := sub_ne_zero.mpr (hinj.ne h)
    have h₁ := sub_ne_zero.mpr ha
    have h₂ := sub_ne_zero.mpr hb
    rw [i4_outer_gap_variation_symm r v b a]
    unfold i4OuterGapVariation
    field_simp [h₀, h₁, h₂]
    ring

theorem i4_outer_word_variation_deriv
    {r v : α → ℝ} (hinj : Function.Injective r) (s : α)
    {F : List α → ℝ → ℝ} {x : ℝ} (hx : ∀ a, x ≠ r a)
    (hF0 : HasDerivAt (F []) 0 x)
    (hF : ∀ a w, HasDerivAt (F (a :: w)) ((x - r a)⁻¹ * F w x) x)
    (a : α) (w : List α) :
    HasDerivAt (i4OuterWordVariation r v s F (a :: w))
      (v a * ((x - r a)⁻¹) ^ 2 * F w x +
        (x - r a)⁻¹ * i4OuterWordVariation r v s F w x) x := by
  have hd : HasDerivAt
      (fun t => -v a * (t - r a)⁻¹ - i4OuterGapVariation r v (w.headD s) a)
      (v a * ((x - r a)⁻¹) ^ 2) x := by
    have hi := ((hasDerivAt_id' x).sub_const (r a)).inv (sub_ne_zero.mpr (hx a))
    refine ((hi.const_mul (-v a)).sub_const (i4OuterGapVariation r v (w.headD s) a)).congr_deriv ?_
    simp only [div_eq_mul_inv, inv_pow]
    ring
  have hg := i4_outer_word_gap_sum_deriv (l := i4OuterGapVariation r v) s a
    (fun u => hF a u) w
  cases w with
  | nil =>
    refine ((hd.mul hF0).add hg).congr_deriv ?_
    simp only [i4OuterWordGapSum, i4OuterWordVariation, mul_zero, add_zero]
  | cons b w =>
    refine ((hd.mul (hF b w)).add hg).congr_deriv ?_
    simp only [i4OuterWordGapSum, i4OuterWordVariation, List.headD_cons]
    linear_combination F w x * i4_outer_variation_cross hinj (v := v) (hx a) (hx b)

end QED.ThreeLoopE

end
