/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.WordData
public import QED.ThreeLoopE.SetEThmRFastTree

/-!
# Fast versions of the checks of a word

In the kernel an argument that occurs twice is computed twice. Here every polynomial is evaluated
before it is used: `strict p f = f p`. `numOK_of_fast`, `zeroOK_of_fast` and `slopeOK_of_fast` give
the checks of `WordData` from their fast versions.
-/

@[expose] public section

open QED.ThreeLoopE.ThmR QED.ThreeLoopE.ThmR.Fast

namespace QED.FourLoop.QuenchedLoop

namespace Sparse

/-- Applies `f` to the polynomial in the opposite order, in front of `q`. The list of monomials and
the coefficients are evaluated. -/
noncomputable def strictR {β : Type} : Sparse → Sparse → (Sparse → β) → β
  | [], q, f => f q
  | m :: p, q, f => is m.1 fun c => strictR p ((c, m.2) :: q) f

/-- Applies `f` to a polynomial, evaluated as in `strictR`. -/
noncomputable def strict {β : Type} (p : Sparse) (f : Sparse → β) : β :=
  strictR p [] fun q => strictR q [] f

theorem strictR_eq {β : Type} : ∀ (p q : Sparse) (f : Sparse → β),
    strictR p q f = f (p.reverse ++ q)
  | [], _, _ => rfl
  | m :: p, q, f => by
    rw [strictR, is_eq, strictR_eq p, List.reverse_cons, List.append_assoc]
    rfl

theorem strict_eq {β : Type} (p : Sparse) (f : Sparse → β) : strict p f = f p := by
  rw [strict, strictR_eq, strictR_eq, List.append_nil, List.append_nil, List.reverse_reverse]

/-- Applies `f` to an evaluated list of numbers. -/
noncomputable def strictL {β : Type} : List ℕ → (List ℕ → β) → β
  | [], f => f []
  | i :: l, f => ns i fun i => strictL l fun l => f (i :: l)

theorem strictL_eq {β : Type} : ∀ (l : List ℕ) (f : List ℕ → β), strictL l f = f l
  | [], _ => rfl
  | i :: l, f => by rw [strictL, ns_eq, strictL_eq l]

/-- Applies `f` to the polynomial in the opposite order, in front of `q`, with evaluated
monomials. -/
noncomputable def fullR {β : Type} : Sparse → Sparse → (Sparse → β) → β
  | [], q, f => f q
  | m :: p, q, f => is m.1 fun c => strictL m.2 fun v => fullR p ((c, v) :: q) f

/-- Applies `f` to an evaluated polynomial. The kernel needs memory for each monomial, therefore
this is only used for short polynomials. -/
noncomputable def full {β : Type} (p : Sparse) (f : Sparse → β) : β :=
  fullR p [] fun q => strictR q [] f

theorem fullR_eq {β : Type} : ∀ (p q : Sparse) (f : Sparse → β),
    fullR p q f = f (p.reverse ++ q)
  | [], _, _ => rfl
  | m :: p, q, f => by
    rw [fullR, is_eq, strictL_eq, fullR_eq p, List.reverse_cons, List.append_assoc]
    rfl

theorem full_eq {β : Type} (p : Sparse) (f : Sparse → β) : full p f = f p := by
  rw [full, fullR_eq, strictR_eq, List.append_nil, List.append_nil, List.reverse_reverse]

/-- Applies `f` to the evaluated polynomials `F i`, in front of `q`. -/
noncomputable def tableF {β : Type} (F : ℕ → Sparse) :
    List ℕ → List Sparse → (List Sparse → β) → β
  | [], q, f => f q
  | i :: l, q, f => full (F i) fun p => tableF F l (p :: q) f

theorem tableF_eq {β : Type} (F : ℕ → Sparse) : ∀ (l : List ℕ) (q : List Sparse)
    (f : List Sparse → β), tableF F l q f = f ((l.map F).reverse ++ q)
  | [], _, _ => rfl
  | i :: l, q, f => by
    rw [tableF, full_eq, tableF_eq F l, List.map_cons, List.reverse_cons, List.append_assoc]
    rfl

/-- Applies `f` to the tree, whose keys and coefficients are evaluated. -/
noncomputable def forceN : Tree → (Tree → Bool) → Bool
  | .leaf, f => f .leaf
  | .node k c l r, f => ns k fun k => is c fun c => forceN l fun l => forceN r fun r =>
      f (.node k c l r)

theorem forceN_eq : ∀ (t : Tree) (f : Tree → Bool), forceN t f = f t
  | .leaf, _ => rfl
  | .node k c l r, f => by rw [forceN, ns_eq, is_eq, forceN_eq l, forceN_eq r]

/-- Adds a polynomial to a tree, `300` monomials at a time. The tree is evaluated after each
part. -/
noncomputable def addF : ℕ → Sparse → Tree → (Tree → Bool) → Bool
  | 0, p, t, f => forceN (t.addAll 1 p) f
  | n + 1, p, t, f => forceN (t.addAll 1 (p.take 300)) fun t => match p.drop 300 with
    | [] => f t
    | m :: q => addF n (m :: q) t f

theorem addF_eq : ∀ (n : ℕ) (p : Sparse) (t : Tree) (f : Tree → Bool),
    addF n p t f = f (t.addAll 1 p)
  | 0, _, _, _ => forceN_eq _ _
  | n + 1, p, t, f => by
    have h : ∀ (q r : Sparse) (t : Tree), (t.addAll 1 q).addAll 1 r = t.addAll 1 (q ++ r) := by
      intro q
      induction q with
      | nil => intro r t; rfl
      | cons m q ih => intro r t; exact ih r _
    rw [addF, forceN_eq]
    have h1 := h (p.take 300) (p.drop 300) t
    rw [List.take_append_drop] at h1
    rw [← h1]
    split
    · next e => rw [e]; rfl
    · next m q e => rw [e, addF_eq n]

/-- Adds the polynomials `F a` to a tree, one after the other. -/
noncomputable def rowsF {A : Type} (F : A → (Sparse → Bool) → Bool) : List A → Tree → Bool
  | [], t => t.zero
  | a :: l, t => F a fun p => p.all (fun m => decide (m.2.length < 16)) &&
      addF 100 p t fun t' => rowsF F l t'

/-- **The fast check that a sum of polynomials is zero.** -/
theorem sameTotal_of_fast {A : Type} {F : A → (Sparse → Bool) → Bool} {f : A → Sparse}
    (hF : ∀ a k, F a k = k (f a)) {l : List A} (h : rowsF F l .leaf = true) :
    sameTotal l f [] = true := by
  have key : ∀ (l : List A) (t : Tree), rowsF F l t =
      Tree.rows f l t fun t => (Tree.addAll (-1) [] t).zero := by
    intro l
    induction l with
    | nil => intro t; rfl
    | cons a l ih =>
      intro t
      rw [rowsF, hF, Tree.rows]
      simp only [addF_eq, ih, Tree.force_eq]
  rw [sameTotal, ← key, h]
  rfl

end Sparse

namespace Num

open Sparse

/-- The polynomial of a list of scalar products, evaluated step by step. -/
noncomputable def wickF {β : Type} (L : ℕ) : List (ℕ × ℕ) → (Sparse → β) → β
  | [], f => f [(1, [])]
  | p :: l, f => wickF L l fun w => strict (wickOne L p.1 p.2 w) f

theorem wickF_eq {β : Type} (L : ℕ) : ∀ (l : List (ℕ × ℕ)) (f : Sparse → β),
    wickF L l f = f (wick L l)
  | [], _ => rfl
  | p :: l, f => by rw [wickF, wickF_eq L l, strict_eq, wick]

namespace WordData

variable (W : WordData) (S : Data)

/-- The polynomial of one label, evaluated. -/
noncomputable def labelF (t : List ℕ × Sparse) (f : Sparse → Bool) : Bool :=
  wickF W.loop.loops (W.loop.pairs t.1) fun w =>
    full (mul (scale (2 ^ (4 - (W.loop.pairs t.1).length)) [] t.2) w) f

theorem labelF_eq (t : List ℕ × Sparse) (f : Sparse → Bool) :
    W.labelF t f = f (W.labelPoly t) := by
  rw [labelF, wickF_eq, full_eq]
  rfl

/-- The polynomial of one term at rest, evaluated. -/
noncomputable def restF (t : List ℕ × List ℕ × Sparse) (f : Sparse → Bool) : Bool :=
  wickF W.rest.loops (W.rest.pairs t.2.1) fun w => strict (atZero w) fun w =>
    strict (scale (-1) []
      (mul (scale (2 ^ (4 - (W.rest.pairs t.2.1).length)) (raise t.1) t.2.2) w)) f

theorem restF_eq (t : List ℕ × List ℕ × Sparse) (f : Sparse → Bool) :
    W.restF t f = f (scale (-1) [] (W.restMon t)) := by
  rw [restF, wickF_eq, strict_eq, strict_eq]
  rfl

/-- The fast check of the numerator. -/
noncomputable def numF : Bool :=
  rowsF (fun a => match a with
    | .inl m => strict (scale (-2) [] (W.numMon m))
    | .inr t => fun f => W.labelF t fun p => strict (slope p) fun p => strict (slope p) f)
    ((S.tm 0).num.map Sum.inl ++ W.H.map Sum.inr) .leaf

/-- The checks of the atoms and of the powers in the numerator. -/
def atomsOK : Bool :=
  ((List.range W.atom.length).all fun a => (W.atom.getD a []).isEmpty || W.atomOK S a) &&
    ((S.tm 0).num.all fun m => m.2.all fun p =>
      if p.1 = W.y then decide (p.2 % 2 = 0) else !(W.atom.getD p.1 []).isEmpty)

variable {W S}

theorem numOK_of_fast (h1 : W.atomsOK S = true) (h2 : W.numF S = true) : W.numOK S = true := by
  refine Bool.and_eq_true_iff.2 ⟨h1, sameTotal_of_fast (fun a k => ?_) h2⟩
  rcases a with m | t
  · exact strict_eq _ _
  · simp only [labelF_eq, strict_eq, Sum.elim_inr]

variable (W) in
/-- The fast check of the value at rest. -/
noncomputable def zeroF : Bool :=
  rowsF (fun a => match a with
    | .inl t => fun f => W.labelF t fun p => strict (atZero p) f
    | .inr t => W.restF t) (W.H.map Sum.inl ++ W.H₀.map Sum.inr) .leaf

theorem zeroOK_of_fast (h : W.zeroF = true) : W.zeroOK = true := by
  refine sameTotal_of_fast (fun a k => ?_) h
  rcases a with t | t
  · simp only [labelF_eq, strict_eq, Sum.elim_inl]
  · exact restF_eq W t k

/-- The polynomials `envR i`, where the first twelve are taken from a list. -/
def envT (T : List Sparse) (i : ℕ) : Sparse := if i < 12 then T.getD i [] else W.envR i

theorem envT_eq : W.envT ((([11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0].map W.envR).reverse) ++ []) =
    W.envR := by
  funext i
  unfold envT
  split
  · next h => interval_cases i <;> rfl
  · rfl

variable (W) in
/-- The fast check of the derivative at rest. -/
noncomputable def slopeF : Bool := tableF W.envR [11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] [] fun T =>
  rowsF (fun a => match a with
    | .inl t => fun f => W.labelF t fun p => strict (atZero (slope p)) fun p =>
        strict (scale 2 [10] (subst (W.envT T) p)) f
    | .inr t => W.restF t) (W.H.map Sum.inl ++ W.H₁.map Sum.inr) .leaf

theorem slopeOK_of_fast (h : W.slopeF = true) : W.slopeOK = true := by
  rw [slopeF, tableF_eq, envT_eq] at h
  refine sameTotal_of_fast (fun a k => ?_) h
  rcases a with t | t
  · simp only [labelF_eq, strict_eq, Sum.elim_inl]
  · exact restF_eq W t k

end WordData

end Num

end QED.FourLoop.QuenchedLoop
end
