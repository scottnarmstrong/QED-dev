/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Set (e), master I₄: word functionals for the endpoint expansions

Functions on words with the deconcatenation product, the reversal with
sign, the exponential of a letter weight, and the substitution of each
letter by a combination of two letters.
-/

@[expose] public section

namespace QED.ThreeLoopE

variable {α β R S : Type*}

/-- The deconcatenation product: the sum of `f u * g v` over the splittings `w = u ++ v`. -/
def i4LimConv [Add R] [Mul R] (f g : List α → R) : List α → R
  | [] => f [] * g []
  | a :: w => f [] * g (a :: w) + i4LimConv (fun u => f (a :: u)) g w

/-- The signed reversal, with the letters already read in `v`. -/
def i4LimRev [Neg R] (f : List α → R) (v : List α) : List α → R
  | [] => f v
  | a :: w => -i4LimRev f (a :: v) w

/-- Each letter is replaced by `p` times `b₀` plus `q` times `b₁`. -/
def i4LimPull [Add R] [Mul R] (b₀ b₁ : β) (p q : α → R) (f : List β → R) : List α → R
  | [] => f []
  | a :: w => p a * i4LimPull b₀ b₁ p q (fun u => f (b₀ :: u)) w +
      q a * i4LimPull b₀ b₁ p q (fun u => f (b₁ :: u)) w

/-- The product of the weights of the letters over the factorial of the length. -/
noncomputable def i4LimExp [CommRing R] [Algebra ℚ R] (χ : α → R) (w : List α) : R :=
  algebraMap ℚ R (1 / (w.length.factorial : ℚ)) * (w.map χ).prod

section Hom

variable {φ : R → S}

theorem i4_lim_conv_hom [Add R] [Mul R] [Add S] [Mul S]
    (ha : ∀ x y, φ (x + y) = φ x + φ y) (hm : ∀ x y, φ (x * y) = φ x * φ y)
    (f g : List α → R) (w : List α) :
    φ (i4LimConv f g w) = i4LimConv (fun u => φ (f u)) (fun u => φ (g u)) w := by
  induction w generalizing f with
  | nil => exact hm _ _
  | cons a w ih => simp only [i4LimConv, ha, hm, ih]

theorem i4_lim_rev_hom [Neg R] [Neg S] (hn : ∀ x, φ (-x) = -φ x) (f : List α → R) (v w : List α) :
    φ (i4LimRev f v w) = i4LimRev (fun u => φ (f u)) v w := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih => simp only [i4LimRev, hn, ih]

theorem i4_lim_pull_hom [Add R] [Mul R] [Add S] [Mul S]
    (ha : ∀ x y, φ (x + y) = φ x + φ y) (hm : ∀ x y, φ (x * y) = φ x * φ y)
    (b₀ b₁ : β) (p q : α → R) (f : List β → R) (w : List α) :
    φ (i4LimPull b₀ b₁ p q f w) =
      i4LimPull b₀ b₁ (fun a => φ (p a)) (fun a => φ (q a)) (fun u => φ (f u)) w := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih => simp only [i4LimPull, ha, hm, ih]

end Hom

theorem i4_lim_conv_congr [Add R] [Mul R] {f g f' g' : List α → R} {w : List α}
    (hf : ∀ u, u.length ≤ w.length → f u = f' u) (hg : ∀ u, u.length ≤ w.length → g u = g' u) :
    i4LimConv f g w = i4LimConv f' g' w := by
  induction w generalizing f f' with
  | nil => simp only [i4LimConv, hf [] le_rfl, hg [] le_rfl]
  | cons a w ih =>
    simp only [i4LimConv]
    rw [hf [] (Nat.zero_le _), hg (a :: w) le_rfl, ih (f' := fun u => f' (a :: u))
      (fun u hu => hf (a :: u) (by simpa using hu)) (fun u hu => hg u (hu.trans (by simp)))]

variable [CommRing R]

theorem i4_lim_conv_mul_left (c : R) (f g : List α → R) (w : List α) :
    i4LimConv (fun u => c * f u) g w = c * i4LimConv f g w := by
  induction w generalizing f with
  | nil => exact mul_assoc _ _ _
  | cons a w ih => simp only [i4LimConv, ih]; ring

theorem i4_lim_conv_add_left (f f' g : List α → R) (w : List α) :
    i4LimConv (fun u => f u + f' u) g w = i4LimConv f g w + i4LimConv f' g w := by
  induction w generalizing f f' with
  | nil => exact add_mul _ _ _
  | cons a w ih => simp only [i4LimConv, ih]; ring

theorem i4_lim_conv_assoc (f g h : List α → R) (w : List α) :
    i4LimConv (i4LimConv f g) h w = i4LimConv f (i4LimConv g h) w := by
  induction w generalizing f with
  | nil => exact mul_assoc _ _ _
  | cons a w ih =>
    simp only [i4LimConv]
    rw [i4_lim_conv_add_left, i4_lim_conv_mul_left, ih]
    ring

theorem i4_lim_pull_mul (b₀ b₁ : β) (p q : α → R) (c : R) (f : List β → R) (w : List α) :
    i4LimPull b₀ b₁ p q (fun u => c * f u) w = c * i4LimPull b₀ b₁ p q f w := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih => simp only [i4LimPull, ih]; ring

theorem i4_lim_pull_add (b₀ b₁ : β) (p q : α → R) (f g : List β → R) (w : List α) :
    i4LimPull b₀ b₁ p q (fun u => f u + g u) w =
      i4LimPull b₀ b₁ p q f w + i4LimPull b₀ b₁ p q g w := by
  induction w generalizing f g with
  | nil => rfl
  | cons a w ih => simp only [i4LimPull, ih]; ring

theorem i4_lim_pull_conv (b₀ b₁ : β) (p q : α → R) (f g : List β → R) (w : List α) :
    i4LimPull b₀ b₁ p q (i4LimConv f g) w =
      i4LimConv (i4LimPull b₀ b₁ p q f) (i4LimPull b₀ b₁ p q g) w := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih =>
    simp only [i4LimPull, i4LimConv]
    simp only [i4_lim_pull_add, i4_lim_pull_mul, i4_lim_conv_add_left, i4_lim_conv_mul_left, ih]
    ring

theorem i4_lim_pull_append (b₀ b₁ : β) (p q : α → R) (f : List β → R) (w : List α) (a : α) :
    i4LimPull b₀ b₁ p q f (w ++ [a]) =
      p a * i4LimPull b₀ b₁ p q (fun u => f (u ++ [b₀])) w +
        q a * i4LimPull b₀ b₁ p q (fun u => f (u ++ [b₁])) w := by
  induction w generalizing f with
  | nil => rfl
  | cons e w ih => simp only [List.cons_append, i4LimPull, ih]; ring

theorem i4_lim_rev_eq (f : List α → R) (v w : List α) :
    i4LimRev f v w = (-1) ^ w.length * f (w.reverse ++ v) := by
  induction w generalizing v with
  | nil => simp [i4LimRev]
  | cons a w ih => simp only [i4LimRev, ih, List.length_cons, List.reverse_cons,
      List.append_assoc, List.cons_append, List.nil_append]; ring

theorem i4_lim_pull_rev (b₀ b₁ : β) (p q : α → R) (f : List β → R) (w : List α) :
    i4LimRev (i4LimPull b₀ b₁ p q f) [] w = i4LimPull b₀ b₁ p q (i4LimRev f []) w := by
  have h (f : List β → R) (w : List α) : i4LimPull b₀ b₁ p q f w.reverse =
      i4LimPull b₀ b₁ p q (fun u => f u.reverse) w := by
    induction w generalizing f with
    | nil => rfl
    | cons a w ih => simp only [List.reverse_cons, i4_lim_pull_append, i4LimPull, ih]
  have h' (f : List β → R) (w : List α) : i4LimPull b₀ b₁ p q
      (fun u => (-1) ^ u.length * f u) w = (-1) ^ w.length * i4LimPull b₀ b₁ p q f w := by
    induction w generalizing f with
    | nil => rfl
    | cons a w ih =>
      simp only [i4LimPull, List.length_cons, pow_succ, mul_assoc]
      rw [ih (fun u => -1 * f (b₀ :: u)), ih (fun u => -1 * f (b₁ :: u))]
      simp only [i4_lim_pull_mul]
      ring
  rw [i4_lim_rev_eq, List.append_nil, h, ← h']
  congr 1
  funext u
  rw [i4_lim_rev_eq, List.append_nil]

theorem i4_lim_conv_append (f g : List α → R) (w : List α) (a : α) :
    i4LimConv f g (w ++ [a]) = i4LimConv f (fun u => g (u ++ [a])) w + f (w ++ [a]) * g [] := by
  induction w generalizing f with
  | nil => rfl
  | cons e w ih => simp only [List.cons_append, i4LimConv, ih]; ring

theorem i4_lim_conv_mul_right (c : R) (f g : List α → R) (w : List α) :
    i4LimConv f (fun u => c * g u) w = c * i4LimConv f g w := by
  induction w generalizing f with
  | nil => simp only [i4LimConv]; ring
  | cons a w ih => simp only [i4LimConv, ih]; ring

theorem i4_lim_conv_rev (f g : List α → R) (w : List α) :
    i4LimRev (i4LimConv f g) [] w = i4LimConv (i4LimRev g []) (i4LimRev f []) w := by
  have hr (f : List α → R) : i4LimRev f [] = fun w => (-1) ^ w.length * f w.reverse := by
    funext w
    rw [i4_lim_rev_eq, List.append_nil]
  simp only [hr]
  induction w generalizing g with
  | nil => simp only [i4LimConv, List.length_nil, List.reverse_nil]; ring
  | cons a w ih =>
    simp only [i4LimConv, List.reverse_cons, i4_lim_conv_append, List.length_cons, pow_succ,
      List.reverse_nil, List.length_nil]
    have h := ih (fun u => -1 * g (u ++ [a]))
    simp only [i4_lim_conv_mul_right] at h
    simp only [mul_assoc] at h ⊢
    rw [← h]
    ring

section Exp

variable [Algebra ℚ R]

theorem i4_lim_exp_nil (χ : α → R) : i4LimExp χ [] = 1 := by simp [i4LimExp]

theorem i4_lim_exp_rev (χ : α → R) (w : List α) :
    i4LimRev (i4LimExp χ) [] w = i4LimExp (fun a => -χ a) w := by
  have h : (w.map fun a => -χ a).prod = (-1) ^ w.length * (w.map χ).prod := by
    induction w with
    | nil => simp
    | cons a w ih => simp only [List.map_cons, List.prod_cons, ih, List.length_cons]; ring
  rw [i4_lim_rev_eq, List.append_nil, i4LimExp, i4LimExp, h, List.length_reverse,
    List.map_reverse, List.prod_reverse]
  ring

theorem i4_lim_pull_exp (b₀ b₁ : β) (p q : α → R) (χ : β → R) (w : List α) :
    i4LimPull b₀ b₁ p q (i4LimExp χ) w = i4LimExp (fun a => p a * χ b₀ + q a * χ b₁) w := by
  have h (F : ℕ → R) (w : List α) :
      i4LimPull b₀ b₁ p q (fun u => F u.length * (u.map χ).prod) w =
        F w.length * (w.map fun a => p a * χ b₀ + q a * χ b₁).prod := by
    induction w generalizing F with
    | nil => rfl
    | cons a w ih =>
      simp only [i4LimPull, List.length_cons, List.map_cons, List.prod_cons]
      have hc (b : β) : (fun u : List β => F (u.length + 1) * (χ b * (u.map χ).prod)) =
          fun u => χ b * ((fun n => F (n + 1)) u.length * (u.map χ).prod) := by
        funext u; ring
      rw [hc, hc, i4_lim_pull_mul, i4_lim_pull_mul, ih (fun n => F (n + 1))]
      ring
  exact h (fun n => algebraMap ℚ R (1 / (n.factorial : ℚ))) w

theorem i4_lim_exp_add (x y : R) (χ : α → R) (w : List α) :
    i4LimConv (i4LimExp fun a => x * χ a) (i4LimExp fun a => y * χ a) w =
      i4LimExp (fun a => (x + y) * χ a) w := by
  have hp (x : R) (w : List α) :
      (w.map fun a => x * χ a).prod = x ^ w.length * (w.map χ).prod := by
    induction w with
    | nil => simp
    | cons a w ih => simp only [List.map_cons, List.prod_cons, ih, List.length_cons]; ring
  have h (F G : ℕ → R) (w : List α) :
      i4LimConv (fun u => F u.length * (u.map χ).prod)
          (fun u => G u.length * (u.map χ).prod) w =
        (∑ i ∈ Finset.range (w.length + 1), F i * G (w.length - i)) *
          (w.map χ).prod := by
    induction w generalizing F with
    | nil => simp [i4LimConv]
    | cons a w ih =>
      simp only [i4LimConv, List.length_cons, List.map_cons, List.prod_cons]
      have hc : (fun u : List α => F (u.length + 1) * (χ a * (u.map χ).prod)) =
          fun u => χ a * ((fun n => F (n + 1)) u.length * (u.map χ).prod) := by
        funext u; ring
      rw [hc, i4_lim_conv_mul_left, ih (fun n => F (n + 1)),
        Finset.sum_range_succ' _ (w.length + 1)]
      simp only [Nat.add_sub_add_right, List.length_nil, List.map_nil, List.prod_nil, Nat.sub_zero]
      ring
  have he (x : R) : (i4LimExp fun a => x * χ a) = fun u =>
      (fun n => algebraMap ℚ R (1 / (n.factorial : ℚ)) * x ^ n) u.length * (u.map χ).prod := by
    funext u
    rw [i4LimExp, hp]
    ring
  rw [he x, he y, he (x + y)]
  refine (h (fun n => algebraMap ℚ R (1 / (n.factorial : ℚ)) * x ^ n)
    (fun n => algebraMap ℚ R (1 / (n.factorial : ℚ)) * y ^ n) w).trans ?_
  congr 1
  simp only [add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hq : (1 / (i.factorial : ℚ)) * (1 / ((w.length - i).factorial : ℚ)) =
      1 / (w.length.factorial : ℚ) * (w.length.choose i : ℚ) := by
    have h₁ : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h₂ : ((w.length - i).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h₃ : (w.length.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h₄ := Nat.choose_mul_factorial_mul_factorial hi'
    have h₅ : (w.length.choose i : ℚ) * i.factorial * (w.length - i).factorial =
      w.length.factorial := by exact_mod_cast h₄
    field_simp
    linear_combination -h₅
  have hq' := congrArg (algebraMap ℚ R) hq
  simp only [map_mul, map_natCast] at hq'
  linear_combination (x ^ i * y ^ (w.length - i)) * hq'

end Exp

end QED.ThreeLoopE

end
