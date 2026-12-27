/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.SparsePoly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sums of polynomials of degree at most 31, compared in the kernel

`Sparse.sameTotal` compares polynomials with fewer than 16 variables in every monomial. With the
dimension as a further variable the monomials are longer. `sameLong` is the same check with the
numbers `∑ 32 ^ i` of the monomials, for fewer than 32 variables, and `long_eq` is its soundness.
-/

@[expose] public section

namespace QED.FourLoop.QuenchedLoop.Num.Inner

open Sparse

/-- The number of a monomial. -/
def code (l : List ℕ) : ℕ := (l.map fun i => 32 ^ i).sum

/-- Adds all monomials of a polynomial, multiplied by `s`. -/
def addAll (s : ℤ) : Sparse → Tree → Tree
  | [], t => t
  | m :: p, t => addAll s p (t.add (code m.2) (s * m.1))

/-- Adds the monomials of the polynomials `f a`, multiplied by `n`, and applies `g` to the tree,
which is evaluated after each of them. -/
def rows {A : Type} (n : ℤ) (f : A → Sparse) : List A → Tree → (Tree → Bool) → Bool
  | [], t, g => g t
  | a :: l, t, g => (f a).all (fun m => decide (m.2.length < 32)) &&
      (addAll n (f a) t).force fun t' => rows n f l t' g

/-- **The check that two sums of polynomials are equal**, for long sums. -/
def sameLong {A B : Type} (l : List A) (f : A → Sparse) (l' : List B) (f' : B → Sparse) : Bool :=
  rows 1 f l .leaf fun t => rows (-1) f' l' t Tree.zero

/-! ### The numbers of the monomials -/

theorem code_split (a : ℕ) : ∀ l : List ℕ, ∃ lo hi,
    code l = lo + l.count a * 32 ^ a + 32 ^ (a + 1) * hi ∧ lo * 32 ≤ l.length * 32 ^ a
  | [] => ⟨0, 0, by simp [code], by simp⟩
  | b :: l => by
    obtain ⟨lo, hi, h, hl⟩ := code_split a l
    have e : code (b :: l) = 32 ^ b + code l := by simp [code]
    rcases lt_trichotomy b a with hb | hb | hb
    · refine ⟨lo + 32 ^ b, hi, ?_, ?_⟩
      · rw [e, h, List.count_cons_of_ne hb.ne]
        ring
      · have h1 : 32 ^ (b + 1) ≤ 32 ^ a := Nat.pow_le_pow_right (by norm_num) hb
        rw [List.length_cons, add_mul, add_mul, ← pow_succ, one_mul]
        exact add_le_add hl h1
    · subst hb
      refine ⟨lo, hi, ?_, hl.trans (Nat.mul_le_mul_right _ (by simp))⟩
      rw [e, h, List.count_cons_self]
      ring
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hb
      refine ⟨lo, hi + 32 ^ c, ?_, hl.trans (Nat.mul_le_mul_right _ (by simp))⟩
      rw [e, h, List.count_cons_of_ne hb.ne']
      ring

theorem count_eq (a : ℕ) {l : List ℕ} (h : l.length < 32) :
    l.count a = code l / 32 ^ a % 32 := by
  obtain ⟨lo, hi, e, hl⟩ := code_split a l
  have p : 0 < 32 ^ a := by positivity
  have h1 : lo < 32 ^ a := by nlinarith
  have h2 : code l = lo + 32 ^ a * (l.count a + 32 * hi) := by
    rw [e]
    ring
  have h3 : l.count a < 32 := List.count_le_length.trans_lt h
  rw [h2, Nat.add_mul_div_left _ _ p, Nat.div_eq_of_lt h1, zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt h3]

theorem code_inj {l l' : List ℕ} (h : l.length < 32) (h' : l'.length < 32)
    (e : code l = code l') : l.Perm l' :=
  List.perm_iff_count.mpr fun a => by rw [count_eq a h, count_eq a h', e]

/-- The value of the monomial with a given number. -/
noncomputable def ofCode (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  open Classical in
  if h : ∃ l : List ℕ, l.length < 32 ∧ code l = k then (h.choose.map x).prod else 0

theorem ofCode_code (x : ℕ → ℝ) {l : List ℕ} (h : l.length < 32) :
    ofCode x (code l) = (l.map x).prod := by
  have h1 : ∃ l' : List ℕ, l'.length < 32 ∧ code l' = code l := ⟨l, h, rfl⟩
  rw [ofCode, dite_eq_left h1]
  exact ((code_inj h1.choose_spec.1 h h1.choose_spec.2).map x).prod_eq

/-! ### Soundness -/

theorem val_addAll (x : ℕ → ℝ) (s : ℤ) : ∀ (p : Sparse) (t : Tree),
    (∀ m ∈ p, m.2.length < 32) →
      (addAll s p t).val (ofCode x) = t.val (ofCode x) + s * Sparse.val x p
  | [], t, _ => by simp [addAll]
  | m :: p, t, h => by
    rw [addAll, val_addAll x s p _ fun m' hm => h m' (List.mem_cons_of_mem _ hm),
      Tree.val_add, ofCode_code x (h m List.mem_cons_self), val_cons]
    push_cast
    ring

theorem rows_val {A : Type} (n : ℤ) (f : A → Sparse) (x : ℕ → ℝ) (g : Tree → Bool) :
    ∀ (l : List A) (t : Tree), rows n f l t g = true →
      ∃ t', g t' = true ∧ t'.val (ofCode x) = t.val (ofCode x) + n * Sparse.val x (total l f)
  | [], t, h => ⟨t, h, by simp [total]⟩
  | a :: l, t, h => by
    rw [rows, Bool.and_eq_true, Tree.force_eq] at h
    simp only [List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨t', h1, h2⟩ := rows_val n f x g l _ h.2
    refine ⟨t', h1, ?_⟩
    rw [h2, val_addAll x _ _ _ h.1]
    simp only [total, List.flatMap_cons, val_append]
    ring

/-- **Two sums of polynomials that pass the check have the same value.** -/
theorem long_eq {A B : Type} {l : List A} {f : A → Sparse} {l' : List B} {f' : B → Sparse}
    (h : sameLong l f l' f' = true) (x : ℕ → ℝ) : val x (total l f) = val x (total l' f') := by
  obtain ⟨t, h1, h2⟩ := rows_val 1 f x _ l _ h
  obtain ⟨t', h3, h4⟩ := rows_val (-1) f' x _ l' _ h1
  have h5 := Tree.val_zero (ofCode x) _ h3
  rw [h4, h2] at h5
  simp only [Tree.val, Int.cast_neg, Int.cast_one] at h5
  linarith

end QED.FourLoop.QuenchedLoop.Num.Inner
end
