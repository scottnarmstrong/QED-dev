/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.WordFast

/-!
# The checks of a word in several parts

The checks `numOK` and `slopeOK` of `WordData` add a list of polynomials to a search tree. For the
long words one evaluation of the whole list is too large. Here the list is cut into parts: `part`
adds the next polynomials to a given tree and compares the result with a second given tree, from
which the next part starts. `numOK_of_parts` and `slopeOK_of_parts` put the parts together.
-/

@[expose] public section

open QED.ThreeLoopE.ThmR QED.ThreeLoopE.ThmR.Fast

namespace QED.FourLoop.QuenchedLoop

namespace Sparse

/-! ### Trees -/

/-- Two trees are equal. -/
def Tree.eqb : Tree → Tree → Bool
  | .leaf, .leaf => true
  | .node k c l r, .node k' c' l' r' =>
    Nat.beq k k' && (decide (c = c') && (l.eqb l' && r.eqb r'))
  | _, _ => false

theorem Tree.eq_of_eqb : ∀ {t t' : Tree}, t.eqb t' = true → t = t'
  | .leaf, .leaf, _ => rfl
  | .leaf, .node .., h => by cases h
  | .node .., .leaf, h => by cases h
  | .node k c l r, .node k' c' l' r', h => by
    simp only [Tree.eqb, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    rw [Nat.eq_of_beq_eq_true h1, h2, Tree.eq_of_eqb h3, Tree.eq_of_eqb h4]

section Rows

variable {A : Type} {F : A → (Sparse → Bool) → Bool} {f : A → Sparse}

theorem Tree.rows_append (l l' : List A) (t : Tree) (g : Tree → Bool) :
    Tree.rows f (l ++ l') t g = Tree.rows f l t fun t => Tree.rows f l' t g := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append, Tree.rows, Tree.force_eq, ih]

theorem Tree.addAll_append (p q : Sparse) (t : Tree) :
    t.addAll 1 (p ++ q) = (t.addAll 1 p).addAll 1 q := by
  induction p generalizing t with
  | nil => rfl
  | cons m p ih => exact ih _

/-- Applies `f` to the sum of the polynomials `F a`. -/
noncomputable def gather (F : A → (Sparse → Bool) → Bool) : List A → (Sparse → Bool) → Bool
  | [], k => k []
  | a :: l, k => F a fun p => gather F l fun q => k (p ++ q)

theorem rows_gather (hF : ∀ a k, F a k = k (f a)) (l : List A) (t : Tree) (g : Tree → Bool) :
    (gather F l fun p => p.all (fun m => decide (m.2.length < 16)) && g (t.addAll 1 p)) =
      Tree.rows f l t g := by
  have key (l : List A) (k : Sparse → Bool) : gather F l k = k (l.flatMap f) := by
    induction l generalizing k with
    | nil => rfl
    | cons a l ih => rw [gather, hF, ih, List.flatMap_cons]
  rw [key]
  induction l generalizing t with
  | nil => rfl
  | cons a l ih =>
    rw [Tree.rows, Tree.force_eq, ← ih, List.flatMap_cons, List.all_append, Bool.and_assoc,
      Tree.addAll_append]

/-- Adds the next polynomials of a list to a tree, in groups of the given lengths, and applies `g`
to the result. -/
noncomputable def groups (F : A → (Sparse → Bool) → Bool) :
    List ℕ → List A → Tree → (Tree → Bool) → Bool
  | [], _, t, g => g t
  | n :: ns, l, t, g => gather F (l.take n) fun p =>
      p.all (fun m => decide (m.2.length < 16)) && addF 100 p t fun t' =>
        groups F ns (l.drop n) t' g

theorem groups_eq (hF : ∀ a k, F a k = k (f a)) (ns : List ℕ) (l : List A) (t : Tree)
    (g : Tree → Bool) : groups F ns l t g = Tree.rows f (l.take ns.sum) t g := by
  induction ns generalizing l t with
  | nil => rfl
  | cons n ns ih =>
    simp only [groups, addF_eq, ih]
    rw [rows_gather hF (l.take n) t fun t' => Tree.rows f ((l.drop n).take ns.sum) t' g,
      ← Tree.rows_append, List.sum_cons, List.take_add]

/-- **The next part of a sum of polynomials**: from the tree `t` to the tree `t'`. -/
noncomputable def part (F : A → (Sparse → Bool) → Bool) (ns : List ℕ) (l : List A)
    (t t' : Tree) : Bool :=
  forceN t fun t => groups F ns l t fun s => s.eqb t'

/-- One part, and the rest from the tree `t'`. -/
theorem rows_of_part (hF : ∀ a k, F a k = k (f a)) {ns : List ℕ} {l : List A} {t t' : Tree}
    {g : Tree → Bool} (h : part F ns l t t' = true)
    (h' : Tree.rows f (l.drop ns.sum) t' g = true) : Tree.rows f l t g = true := by
  have key (l : List A) (t : Tree) (g : Tree → Bool) : Tree.rows f l t g =
      ((l.flatMap f).all (fun m => decide (m.2.length < 16)) &&
        g (t.addAll 1 (l.flatMap f))) := by
    induction l generalizing t with
    | nil => rfl
    | cons a l ih =>
      rw [Tree.rows, Tree.force_eq, ih, List.flatMap_cons, List.all_append, Bool.and_assoc,
        Tree.addAll_append]
  rw [part, forceN_eq, groups_eq hF, key, Bool.and_eq_true] at h
  rw [← List.take_append_drop ns.sum l, Tree.rows_append, key, h.1, Tree.eq_of_eqb h.2, h']
  rfl

/-- The last part: all coefficients of the sum are zero. -/
noncomputable def last (F : A → (Sparse → Bool) → Bool) (ns : List ℕ) (l : List A)
    (t : Tree) : Bool :=
  forceN t fun t => decide (l.length ≤ ns.sum) && groups F ns l t Tree.zero

theorem rows_of_last (hF : ∀ a k, F a k = k (f a)) {ns : List ℕ} {l : List A} {t : Tree}
    (h : last F ns l t = true) : Tree.rows f l t Tree.zero = true := by
  rw [last, forceN_eq, Bool.and_eq_true, decide_eq_true_eq, groups_eq hF,
    List.take_of_length_le h.1] at h
  exact h.2

end Rows

end Sparse

namespace Num

open Sparse

namespace WordData

variable (W : WordData) (S : Data)

/-- The polynomials of the check of the numerator, evaluated. -/
noncomputable def numG :
    (List ℤ × List (ℕ × ℕ)) ⊕ (List ℕ × Sparse) → (Sparse → Bool) → Bool
  | .inl m => strict (Sparse.scale (-2) [] (W.numMon m))
  | .inr t => fun f => W.labelF t fun p => strict (slope p) fun p => strict (slope p) f

/-- The list of the check of the numerator. -/
def numL : List ((List ℤ × List (ℕ × ℕ)) ⊕ (List ℕ × Sparse)) :=
  (S.tm 0).num.map Sum.inl ++ W.H.map Sum.inr

/-- A part of the check of the numerator, from the place `a` of the list. -/
noncomputable def numPart (a : ℕ) (ns : List ℕ) (t t' : Sparse.Tree) : Bool :=
  part W.numG ns ((W.numL S).drop a) t t'

/-- The last part of the check of the numerator. -/
noncomputable def numLast (a : ℕ) (ns : List ℕ) (t : Sparse.Tree) : Bool :=
  last W.numG ns ((W.numL S).drop a) t

/-- The parts of the check of the numerator from the place `a` on, with the tree `t`. -/
def NumFrom (a : ℕ) (t : Sparse.Tree) : Prop :=
  Sparse.Tree.rows (Sum.elim (fun m => Sparse.scale (-2) [] (W.numMon m))
    fun t => slope (slope (W.labelPoly t))) ((W.numL S).drop a) t Sparse.Tree.zero = true

/-- The polynomials of the check of the derivative at rest, evaluated. -/
noncomputable def slopeG (T : List Sparse) :
    (List ℕ × Sparse) ⊕ (List ℕ × List ℕ × Sparse) → (Sparse → Bool) → Bool
  | .inl t => fun f => W.labelF t fun p => strict (atZero (slope p)) fun p =>
      strict (Sparse.scale 2 [10] (subst (W.envT T) p)) f
  | .inr t => W.restF t

/-- The list of the check of the derivative at rest. -/
def slopeL : List ((List ℕ × Sparse) ⊕ (List ℕ × List ℕ × Sparse)) :=
  W.H.map Sum.inl ++ W.H₁.map Sum.inr

/-- A part of the check of the derivative at rest, from the place `a` of the list. -/
noncomputable def slopePart (a : ℕ) (ns : List ℕ) (t t' : Sparse.Tree) : Bool :=
  tableF W.envR [11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] [] fun T =>
    part (W.slopeG T) ns (W.slopeL.drop a) t t'

/-- The last part of the check of the derivative at rest. -/
noncomputable def slopeLast (a : ℕ) (ns : List ℕ) (t : Sparse.Tree) : Bool :=
  tableF W.envR [11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] [] fun T =>
    last (W.slopeG T) ns (W.slopeL.drop a) t

/-- The parts of the check of the derivative at rest from the place `a` on, with the tree `t`. -/
def SlopeFrom (a : ℕ) (t : Sparse.Tree) : Prop :=
  Sparse.Tree.rows (Sum.elim
    (fun t => Sparse.scale 2 [10] (subst W.envR (atZero (slope (W.labelPoly t)))))
    fun t => Sparse.scale (-1) [] (W.restMon t)) (W.slopeL.drop a) t Sparse.Tree.zero = true

variable {W S}

theorem numG_eq (a) (k : Sparse → Bool) : W.numG a k =
    k (Sum.elim (fun m => Sparse.scale (-2) [] (W.numMon m))
      (fun t => slope (slope (W.labelPoly t))) a) := by
  rcases a with m | t
  · exact strict_eq _ _
  · simp only [numG, labelF_eq, strict_eq, Sum.elim_inr]

theorem numFrom_part {a : ℕ} {ns : List ℕ} {t t' : Sparse.Tree}
    (h : W.numPart S a ns t t' = true) (h' : W.NumFrom S (a + ns.sum) t') : W.NumFrom S a t :=
  rows_of_part numG_eq h (by rw [List.drop_drop]; exact h')

theorem numFrom_last {a : ℕ} {ns : List ℕ} {t : Sparse.Tree} (h : W.numLast S a ns t = true) :
    W.NumFrom S a t :=
  rows_of_last numG_eq h

/-- **The check of the numerator from its parts.** -/
theorem numOK_of_parts (h1 : W.atomsOK S = true) (h2 : W.NumFrom S 0 .leaf) :
    W.numOK S = true :=
  Bool.and_eq_true_iff.2 ⟨h1, Bool.and_eq_true_iff.2 ⟨rfl, h2⟩⟩

theorem slopeG_eq (a) (k : Sparse → Bool) :
    W.slopeG ((([11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0].map W.envR).reverse) ++ []) a k =
      k (Sum.elim (fun t => Sparse.scale 2 [10] (subst W.envR (atZero (slope (W.labelPoly t)))))
        (fun t => Sparse.scale (-1) [] (W.restMon t)) a) := by
  rcases a with t | t
  · simp only [slopeG, envT_eq, labelF_eq, strict_eq, Sum.elim_inl]
  · exact restF_eq W t k

theorem slopeFrom_part {a : ℕ} {ns : List ℕ} {t t' : Sparse.Tree}
    (h : W.slopePart a ns t t' = true) (h' : W.SlopeFrom (a + ns.sum) t') : W.SlopeFrom a t := by
  rw [slopePart, tableF_eq] at h
  exact rows_of_part slopeG_eq h (by rw [List.drop_drop]; exact h')

theorem slopeFrom_last {a : ℕ} {ns : List ℕ} {t : Sparse.Tree} (h : W.slopeLast a ns t = true) :
    W.SlopeFrom a t := by
  rw [slopeLast, tableF_eq] at h
  exact rows_of_last slopeG_eq h

/-- **The check of the derivative at rest from its parts.** -/
theorem slopeOK_of_parts (h : W.SlopeFrom 0 .leaf) : W.slopeOK = true :=
  Bool.and_eq_true_iff.2 ⟨rfl, h⟩

end WordData

end Num

end QED.FourLoop.QuenchedLoop
end
