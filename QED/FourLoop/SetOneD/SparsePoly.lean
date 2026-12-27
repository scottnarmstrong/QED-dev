/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomials as lists of monomials, compared in the kernel

A `Sparse` polynomial with integer coefficients is a list of monomials; a monomial is its
coefficient and the list of its variables with repetitions, variables being natural numbers. Sums
are concatenations, so nothing is collected. `Sparse.same p q` collects the monomials of `p - q` in
a search tree, ordered by the number `∑ 16 ^ i` over the variables of the monomial, and checks that
all coefficients vanish. It is meant for evaluation in the kernel. `Sparse.val_eq`: if the check
succeeds, then the two polynomials have the same values.
-/

@[expose] public section

namespace QED.FourLoop.QuenchedLoop

/-- A polynomial as a list of monomials: coefficient and variables with repetitions. -/
abbrev Sparse : Type := List (ℤ × List ℕ)

namespace Sparse

/-- The value at the point `x`. -/
noncomputable def val (x : ℕ → ℝ) (p : Sparse) : ℝ :=
  (p.map fun m => (m.1 : ℝ) * (m.2.map x).prod).sum

/-- The product with `n` and with the variables `v`. -/
def scale (n : ℤ) (v : List ℕ) (p : Sparse) : Sparse :=
  if n = 0 then [] else p.map fun m => (n * m.1, v ++ m.2)

/-- The product. -/
def mul (p q : Sparse) : Sparse := p.flatMap fun a => q.map fun b => (a.1 * b.1, a.2 ++ b.2)

/-- The sum over a list of indices. -/
def total {A : Type} (l : List A) (f : A → Sparse) : Sparse := l.flatMap f

section Values

variable (x : ℕ → ℝ)

@[simp]
theorem val_nil : val x [] = 0 := rfl

theorem val_cons (m : ℤ × List ℕ) (p : Sparse) :
    val x (m :: p) = (m.1 : ℝ) * (m.2.map x).prod + val x p := by
  simp [val]

@[simp]
theorem val_append (p q : Sparse) : val x (p ++ q) = val x p + val x q := by
  simp [val]

@[simp]
theorem val_scale (n : ℤ) (v : List ℕ) (p : Sparse) :
    val x (scale n v p) = n * (v.map x).prod * val x p := by
  unfold scale
  split
  · next h => simp [h]
  · induction p with
    | nil => simp
    | cons m p ih =>
      rw [List.map_cons, val_cons, val_cons, ih]
      simp only [List.map_append, List.prod_append, Int.cast_mul]
      ring

@[simp]
theorem val_mul (p q : Sparse) : val x (mul p q) = val x p * val x q := by
  unfold mul
  induction p with
  | nil => simp
  | cons a p ih =>
    have h : val x (q.map fun b => (a.1 * b.1, a.2 ++ b.2)) =
        (a.1 : ℝ) * (a.2.map x).prod * val x q := by
      clear ih
      induction q with
      | nil => simp
      | cons m q ih =>
        rw [List.map_cons, val_cons, val_cons, ih]
        simp only [List.map_append, List.prod_append, Int.cast_mul]
        ring
    rw [List.flatMap_cons, val_append, ih, h, val_cons]
    ring

theorem val_total {A : Type} (l : List A) (f : A → Sparse) :
    val x (total l f) = (l.map fun a => val x (f a)).sum := by
  unfold total
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, val_append, ih, List.map_cons, List.sum_cons]

theorem val_fin {n : ℕ} (f : Fin n → Sparse) :
    val x (total (List.finRange n) f) = ∑ i, val x (f i) := by
  rw [val_total, ← List.ofFn_eq_map, List.sum_ofFn]

end Values

/-! ### Collecting monomials -/

/-- The number of a monomial. -/
def code (l : List ℕ) : ℕ := (l.map fun i => 16 ^ i).sum

/-- A search tree with keys and coefficients. -/
inductive Tree where
  | leaf
  | node (k : ℕ) (c : ℤ) (l r : Tree)

/-- Adds `c` at the key `k`. -/
def Tree.add (k : ℕ) (c : ℤ) : Tree → Tree
  | leaf => node k c leaf leaf
  | node k' c' l r =>
    if k = k' then node k' (c' + c) l r
    else if k < k' then node k' c' (l.add k c) r else node k' c' l (r.add k c)

/-- Adds all monomials of a polynomial, multiplied by `s`. -/
def Tree.addAll (s : ℤ) : Sparse → Tree → Tree
  | [], t => t
  | m :: p, t => addAll s p (t.add (code m.2) (s * m.1))

/-- All coefficients are zero. -/
def Tree.zero : Tree → Bool
  | leaf => true
  | node _ c l r => decide (c = 0) && l.zero && r.zero

/-- **The check that two polynomials are equal.** -/
def same (p q : Sparse) : Bool :=
  (p.all fun m => decide (m.2.length < 16)) && (q.all fun m => decide (m.2.length < 16)) &&
    (Tree.addAll (-1) q (Tree.addAll 1 p .leaf)).zero

/-- Applies `f` to the tree. In the kernel, all nodes are evaluated first. -/
def Tree.force : Tree → (Tree → Bool) → Bool
  | leaf, f => f leaf
  | node k c l r, f => l.force fun l' => r.force fun r' => f (node k c l' r')

/-- Adds the monomials of the polynomials `f a` and applies `g` to the tree, which is evaluated
after each of them. -/
def Tree.rows {A : Type} (f : A → Sparse) : List A → Tree → (Tree → Bool) → Bool
  | [], t, g => g t
  | a :: l, t, g => (f a).all (fun m => decide (m.2.length < 16)) &&
      (addAll 1 (f a) t).force fun t' => rows f l t' g

/-- **The check that a sum of polynomials is equal to `q`**, for long sums. -/
def sameTotal {A : Type} (l : List A) (f : A → Sparse) (q : Sparse) : Bool :=
  (q.all fun m => decide (m.2.length < 16)) &&
    Tree.rows f l .leaf fun t => (Tree.addAll (-1) q t).zero

/-! ### The numbers of the monomials -/

theorem code_split (a : ℕ) : ∀ l : List ℕ, ∃ lo hi,
    code l = lo + l.count a * 16 ^ a + 16 ^ (a + 1) * hi ∧ lo * 16 ≤ l.length * 16 ^ a
  | [] => ⟨0, 0, by simp [code], by simp⟩
  | b :: l => by
    obtain ⟨lo, hi, h, hl⟩ := code_split a l
    have e : code (b :: l) = 16 ^ b + code l := by simp [code]
    rcases lt_trichotomy b a with hb | hb | hb
    · refine ⟨lo + 16 ^ b, hi, ?_, ?_⟩
      · rw [e, h, List.count_cons_of_ne hb.ne]
        ring
      · have h1 : 16 ^ (b + 1) ≤ 16 ^ a := Nat.pow_le_pow_right (by norm_num) hb
        rw [List.length_cons, add_mul, add_mul, ← pow_succ, one_mul]
        exact add_le_add hl h1
    · subst hb
      refine ⟨lo, hi, ?_, hl.trans (Nat.mul_le_mul_right _ (by simp))⟩
      rw [e, h, List.count_cons_self]
      ring
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hb
      refine ⟨lo, hi + 16 ^ c, ?_, hl.trans (Nat.mul_le_mul_right _ (by simp))⟩
      rw [e, h, List.count_cons_of_ne hb.ne']
      ring

theorem count_eq (a : ℕ) {l : List ℕ} (h : l.length < 16) :
    l.count a = code l / 16 ^ a % 16 := by
  obtain ⟨lo, hi, e, hl⟩ := code_split a l
  have p : 0 < 16 ^ a := by positivity
  have h1 : lo < 16 ^ a := by nlinarith
  have h2 : code l = lo + 16 ^ a * (l.count a + 16 * hi) := by
    rw [e]
    ring
  have h3 : l.count a < 16 := List.count_le_length.trans_lt h
  rw [h2, Nat.add_mul_div_left _ _ p, Nat.div_eq_of_lt h1, zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt h3]

theorem code_inj {l l' : List ℕ} (h : l.length < 16) (h' : l'.length < 16)
    (e : code l = code l') : l.Perm l' :=
  List.perm_iff_count.mpr fun a => by rw [count_eq a h, count_eq a h', e]

/-- The value of the monomial with a given number. -/
noncomputable def ofCode (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  open Classical in
  if h : ∃ l : List ℕ, l.length < 16 ∧ code l = k then (h.choose.map x).prod else 0

theorem ofCode_code (x : ℕ → ℝ) {l : List ℕ} (h : l.length < 16) :
    ofCode x (code l) = (l.map x).prod := by
  have h1 : ∃ l' : List ℕ, l'.length < 16 ∧ code l' = code l := ⟨l, h, rfl⟩
  rw [ofCode, dite_eq_left h1]
  exact ((code_inj h1.choose_spec.1 h h1.choose_spec.2).map x).prod_eq

/-! ### Soundness -/

/-- The value of a tree. -/
noncomputable def Tree.val (w : ℕ → ℝ) : Tree → ℝ
  | leaf => 0
  | node k c l r => c * w k + l.val w + r.val w

theorem Tree.val_add (w : ℕ → ℝ) (k : ℕ) (c : ℤ) : ∀ t : Tree,
    (t.add k c).val w = t.val w + c * w k
  | leaf => by simp [Tree.add, Tree.val]
  | node k' c' l r => by
    unfold Tree.add
    split
    · next h =>
      subst h
      simp only [Tree.val, Int.cast_add]
      ring
    · split
      · simp only [Tree.val, Tree.val_add w k c l]
        ring
      · simp only [Tree.val, Tree.val_add w k c r]
        ring

theorem Tree.val_addAll (x : ℕ → ℝ) (s : ℤ) : ∀ (p : Sparse) (t : Tree),
    (∀ m ∈ p, m.2.length < 16) →
      (addAll s p t).val (ofCode x) = t.val (ofCode x) + s * Sparse.val x p
  | [], t, _ => by simp [addAll]
  | m :: p, t, h => by
    rw [addAll, Tree.val_addAll x s p _ fun m' hm => h m' (List.mem_cons_of_mem _ hm),
      Tree.val_add, ofCode_code x (h m List.mem_cons_self), val_cons]
    push_cast
    ring

theorem Tree.val_zero (w : ℕ → ℝ) : ∀ t : Tree, t.zero = true → t.val w = 0
  | leaf, _ => rfl
  | node k c l r, h => by
    simp only [Tree.zero, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [Tree.val, h.1.1, Tree.val_zero w l h.1.2, Tree.val_zero w r h.2]

/-- **Polynomials that pass the check have the same values.** -/
theorem val_eq {p q : Sparse} (h : same p q = true) (x : ℕ → ℝ) : val x p = val x q := by
  simp only [same, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have h1 := Tree.val_zero (ofCode x) _ h.2
  rw [Tree.val_addAll x _ _ _ h.1.2, Tree.val_addAll x _ _ _ h.1.1] at h1
  simp only [Tree.val, Int.cast_neg, Int.cast_one] at h1
  linarith

theorem Tree.force_eq : ∀ (t : Tree) (f : Tree → Bool), t.force f = f t
  | leaf, _ => rfl
  | node k c l r, f => by rw [Tree.force, Tree.force_eq l, Tree.force_eq r]

theorem Tree.rows_val {A : Type} (f : A → Sparse) (x : ℕ → ℝ) (g : Tree → Bool) :
    ∀ (l : List A) (t : Tree), rows f l t g = true →
      ∃ t', g t' = true ∧ t'.val (ofCode x) = t.val (ofCode x) + Sparse.val x (total l f)
  | [], t, h => ⟨t, h, by simp [total]⟩
  | a :: l, t, h => by
    rw [Tree.rows, Bool.and_eq_true, Tree.force_eq] at h
    simp only [List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨t', h1, h2⟩ := Tree.rows_val f x g l _ h.2
    refine ⟨t', h1, ?_⟩
    rw [h2, Tree.val_addAll x _ _ _ h.1]
    simp only [total, List.flatMap_cons, val_append, Int.cast_one]
    ring

/-- **A sum of polynomials that passes the check has the same value.** -/
theorem total_eq {A : Type} {l : List A} {f : A → Sparse} {q : Sparse}
    (h : sameTotal l f q = true) (x : ℕ → ℝ) : val x (total l f) = val x q := by
  simp only [sameTotal, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨t, h1, h2⟩ := Tree.rows_val f x _ l _ h.2
  have h3 := Tree.val_zero (ofCode x) _ h1
  rw [Tree.val_addAll x _ _ _ h.1, h2] at h3
  simp only [Tree.val, Int.cast_neg, Int.cast_one] at h3
  linarith

end Sparse

end QED.FourLoop.QuenchedLoop
end
