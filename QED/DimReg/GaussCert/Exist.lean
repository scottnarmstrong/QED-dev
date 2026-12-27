/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Check
public import QED.DimReg.GaussExist
public import QED.DimReg.FacetCheck

/-!
# Kernel checks of linear combinations: the labels of a sector have values

The two polynomials of a sector are determinants whose entries are linear in the parameters of the
lines. `detP` computes such a determinant with lists of monomials, and `polyOk` compares the result
with a table. Together with the rows of the facets (`FacetFamily.ofCheck`) this gives the data
`GaussForm.Family`, and so every label of the sector has a value (`Sec.valued`).
-/

@[expose] public section

open QED.Algebra.CompactCert Matrix QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.DilVal
open QED.DimReg.ThreeLoop
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.GaussCert

/-! ### Polynomials as lists of monomials -/

/-- A polynomial: exponents and coefficients. -/
abbrev PolyL := List (List ℕ × ℤ)

namespace PolyL

variable {N : ℕ} (x : Fin N → ℝ)

/-- The value at a point. -/
noncomputable def eval (p : PolyL) : ℝ := (p.map fun t => (t.2 : ℝ) * mono t.1 x).sum

/-- An order of the exponents. -/
def lt : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: l, b :: m => if a = b then lt l m else decide (a < b)

/-- One step of the addition of ordered lists; `f` adds the list `p`. -/
def merge (t : List ℕ × ℤ) (p : PolyL) (f : PolyL → PolyL) : PolyL → PolyL
  | [] => t :: p
  | u :: q => if t.1 = u.1 then (t.1, t.2 + u.2) :: f q else
      if lt t.1 u.1 then t :: f (u :: q) else u :: merge t p f q

/-- The sum. -/
def add : PolyL → PolyL → PolyL
  | [] => id
  | t :: p => merge t p (add p)

/-- The product with a monomial. -/
def scale (t : List ℕ × ℤ) (p : PolyL) : PolyL := p.map fun u => (addExp t.1 u.1, t.2 * u.2)

/-- The product. -/
def mul : PolyL → PolyL → PolyL
  | [], _ => []
  | t :: p, q => add (scale t q) (mul p q)

/-- All coefficients are zero. -/
def isZero (p : PolyL) : Bool := p.all fun t => decide (t.2 = 0)

variable {x}

@[simp] theorem eval_nil : eval x [] = 0 := rfl

@[simp] theorem eval_cons (t) (p : PolyL) : eval x (t :: p) = t.2 * mono t.1 x + eval x p := rfl

theorem eval_merge {t : List ℕ × ℤ} {p : PolyL} {f : PolyL → PolyL}
    (h : ∀ q, eval x (f q) = eval x p + eval x q) :
    ∀ q, eval x (merge t p f q) = t.2 * mono t.1 x + eval x p + eval x q
  | [] => by simp [merge]
  | u :: q => by
    rw [merge]
    split_ifs with h1 h2
    · rw [eval_cons, h, eval_cons, h1]
      push_cast
      ring
    · rw [eval_cons, h]
      ring
    · rw [eval_cons, eval_merge h q, eval_cons]
      ring

theorem eval_add : ∀ p q : PolyL, eval x (add p q) = eval x p + eval x q
  | [], q => by simp [add]
  | t :: p, q => by rw [add, eval_merge (eval_add p), eval_cons]

theorem eval_scale (t : List ℕ × ℤ) (p : PolyL) :
    eval x (scale t p) = t.2 * mono t.1 x * eval x p := by
  induction p with
  | nil => simp [scale]
  | cons u p ih =>
    have h : scale t (u :: p) = (addExp t.1 u.1, t.2 * u.2) :: scale t p := rfl
    rw [h, eval_cons, ih, eval_cons, mono_addExp]
    push_cast
    ring

theorem eval_mul : ∀ p q : PolyL, eval x (mul p q) = eval x p * eval x q
  | [], q => by simp [mul]
  | t :: p, q => by rw [mul, eval_add, eval_scale, eval_mul p q, eval_cons]; ring

theorem eval_isZero {p : PolyL} (h : isZero p = true) : eval x p = 0 := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    simp only [isZero, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [eval_cons, h.1, ih h.2]
    simp

/-- A constant. -/
def const (N : ℕ) (c : ℤ) : PolyL := [(List.replicate N 0, c)]

theorem eval_const (c : ℤ) : eval x (const N c) = c := by
  have h : mono (List.replicate N 0) x = 1 := by
    refine Finset.prod_eq_one fun k _ => ?_
    simp [List.getD_eq_getElem?_getD]
  simp [const, h]

/-- The sum of `f h` times the variable of number `h`. -/
def linear (N : ℕ) (f : ℕ → ℤ) : PolyL :=
  (List.range N).flatMap fun h => if f h = 0 then [] else
    [((List.range N).map fun k => if k = h then 1 else 0, f h)]

theorem eval_append (p q : PolyL) : eval x (p ++ q) = eval x p + eval x q := by
  simp [eval]

theorem mono_unit (h : Fin N) :
    mono ((List.range N).map fun k => if k = (h : ℕ) then 1 else 0) x = x h := by
  rw [mono, Finset.prod_eq_single_of_mem h (Finset.mem_univ _) fun k _ hk => ?_]
  · simp
  · have : (k : ℕ) ≠ h := fun h' => hk (Fin.ext h')
    simp [this]

theorem eval_linear (f : ℕ → ℤ) : eval x (linear N f) = ∑ h : Fin N, (f h : ℝ) * x h := by
  have key : ∀ l : List ℕ, (∀ h ∈ l, h < N) → eval x (l.flatMap fun h => if f h = 0 then [] else
      [((List.range N).map fun k => if k = h then 1 else 0, f h)]) =
        (l.map fun h => (f h : ℝ) * if h' : h < N then x ⟨h, h'⟩ else 0).sum := by
    intro l hl
    induction l with
    | nil => rfl
    | cons h l ih =>
      have h1 := hl h List.mem_cons_self
      rw [List.flatMap_cons, eval_append, ih fun h' hh => hl h' (List.mem_cons_of_mem _ hh),
        List.map_cons, List.sum_cons, dite_eq_left h1]
      congr 1
      split_ifs with h2
      · simp [h2]
      · rw [eval_cons, eval_nil, add_zero]
        exact congrArg _ (mono_unit ⟨h, h1⟩)
  rw [linear, key _ fun h hh => List.mem_range.1 hh]
  have h2 : ∀ n (g : ℕ → ℝ), ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
    intro n g
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
      simp
  rw [h2, Finset.sum_range]
  simp

/-- The determinant of a matrix of polynomials in `N` variables. -/
def det (N : ℕ) : ℕ → (ℕ → ℕ → PolyL) → PolyL
  | 0, _ => const N 1
  | n + 1, M => (List.range (n + 1)).foldr (fun j r => add (scale ([], (-1) ^ j)
      (mul (M 0 j) (det N n fun a b => M (a + 1) (if b < j then b else b + 1)))) r) []

theorem eval_det : ∀ (n : ℕ) (M : ℕ → ℕ → PolyL),
    eval x (det N n M) = (of fun i j : Fin n => eval x (M i j)).det
  | 0, M => by rw [det, eval_const]; simp
  | n + 1, M => by
    have h1 : ∀ l : List ℕ, eval x (l.foldr (fun j r => add (scale ([], (-1) ^ j)
        (mul (M 0 j) (det N n fun a b => M (a + 1) (if b < j then b else b + 1)))) r) []) =
          (l.map fun j => (-1 : ℝ) ^ j * (eval x (M 0 j) * (of fun a b : Fin n =>
            eval x (M (a + 1) (if (b : ℕ) < j then b else b + 1))).det)).sum := by
      intro l
      induction l with
      | nil => rfl
      | cons j l ih =>
        rw [List.foldr_cons, eval_add, ih, eval_scale, eval_mul, eval_det n, mono_nil]
        simp
    have h2 : ∀ n (g : ℕ → ℝ), ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
      intro n g
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
        simp
    rw [det, h1, h2, Finset.sum_range, det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc]
    congr 3
    ext a b
    simp only [of_apply, submatrix_apply, Fin.val_succ]
    congr 2
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs <;> rfl

end PolyL

/-! ### The polynomials of a sector -/

/-- The table of a sector: the exponents of the first polynomial with their coefficients, the
exponents of the second polynomial with their coefficients `c₀ + c₁ t`. -/
structure Tab where
  /-- The first polynomial. -/
  U : List (List ℕ × ℤ)
  /-- The second polynomial. -/
  Φ : List (List ℕ × ℤ × ℤ)

/-- All monomials with their coefficients. -/
def Tab.all (τ : Tab) : List (List ℕ × ℤ × ℤ) := (τ.U.map fun p => (p.1, p.2, 0)) ++ τ.Φ

/-- The coefficient of an exponent. -/
def look : List (List ℕ × ℤ × ℤ) → List ℕ → ℤ × ℤ
  | [], _ => (0, 0)
  | p :: l, e => if p.1 = e then p.2 else look l e

/-- The exponents of a table. -/
def Tab.polyU (τ : Tab) : NPoly := τ.U.map fun p => (p.1, 1)

/-- The exponents of a table. -/
def Tab.polyΦ (τ : Tab) : NPoly := τ.Φ.map fun p => (p.1, 1)

/-- The entries of the matrix of a sector. -/
def Sec.entry (S : Sec) (i j : ℕ) : PolyL :=
  PolyL.linear S.N fun h => (S.var h).u.getD i 0 * (S.var h).u.getD j 0

/-- The finite check of a table: the coefficients are positive for `t > 0`, and the polynomials are
the determinants. -/
def Tab.ok (τ : Tab) (P : Prob) (k : ℕ) : Bool :=
  let S := P.sec k
  let u := PolyL.det S.N P.L S.entry
  let v := PolyL.det S.N (P.L + 1) S.entry
  let part (s : ℤ) (f : ℕ → ℤ) (c : ℤ × ℤ → ℤ) : Bool :=
    PolyL.isZero (PolyL.add (PolyL.add (PolyL.mul (PolyL.linear S.N f) τ.U)
      (PolyL.scale ([], s) v)) (τ.Φ.map fun p => (p.1, -c p.2)))
  (τ.all.all fun p => decide (look τ.all p.1 = p.2) &&
    (decide (0 ≤ p.2.1) && (decide (0 ≤ p.2.2) && decide (0 < p.2.1 + p.2.2)))) &&
  (PolyL.isZero (PolyL.add u (τ.U.map fun p => (p.1, -p.2))) &&
  (part P.s₀ (fun h => (S.var h).a) Prod.fst && part P.s₁ (fun h => (S.var h).b) Prod.snd))

theorem eval_neg_map {N : ℕ} {x : Fin N → ℝ} {α : Type} (l : List (List ℕ × α)) (c : α → ℤ) :
    PolyL.eval x (l.map fun p => (p.1, -c p.2)) =
      -(l.map fun p => (c p.2 : ℝ) * mono p.1 x).sum := by
  induction l with
  | nil => simp
  | cons p l ih => 
    rw [List.map_cons, PolyL.eval_cons, ih, List.map_cons, List.sum_cons]
    push_cast
    ring

variable {P : Prob} {d t : ℝ} {k : ℕ}

/-- The coefficients of a table. -/
noncomputable def Tab.coeff (τ : Tab) (t : ℝ) (e : List ℕ) : ℝ :=
  (look τ.all e).1 + (look τ.all e).2 * t

/-- The weights of a family from a list. -/
def wOf (N : ℕ) (w : List ℕ) (i : Fin N) : ℕ := w.getD i 0

/-- The matrix of a sector at a point of the lines. -/
theorem Sec.entry_eval {S : Sec} {L : ℕ} (h : ∀ h < S.N, (S.var h).isLine L = true)
    (x : Fin S.N → ℝ) (i j : Fin (L + 1)) :
    PolyL.eval x (S.entry i j) = (S.form L t).Q (mellinZeroExtend S.lines x) i j := by
  rw [Sec.entry, PolyL.eval_linear, GaussForm.Q_extend, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Sec.form_line (h b b.2), Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Var.vec, Var.vec]
  push_cast
  exact mul_comm _ _

/-- What the check of a table says about its coefficients. -/
theorem Tab.coeff_eq {τ : Tab} (h : τ.ok P k = true) {p : List ℕ × ℤ × ℤ} (hp : p ∈ τ.all) :
    τ.coeff t p.1 = p.2.1 + p.2.2 * t := by
  simp only [Tab.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rw [Tab.coeff, (h.1 p hp).1]

theorem Tab.coeff_pos {τ : Tab} (h : τ.ok P k = true) (ht : 0 < t) {e : List ℕ × ℕ}
    (he : e ∈ τ.polyU ++ τ.polyΦ) : 0 < τ.coeff t e.1 := by
  obtain ⟨p, hp, h1⟩ : ∃ p ∈ τ.all, p.1 = e.1 := by
    rcases List.mem_append.1 he with he | he
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
      exact ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨p, hp, rfl⟩), rfl⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
      exact ⟨p, List.mem_append_right _ hp, rfl⟩
  rw [← h1, Tab.coeff_eq h hp]
  simp only [Tab.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨-, h2, h3, h4⟩ := h.1 p hp
  have h2' : (0 : ℝ) ≤ p.2.1 := by exact_mod_cast h2
  have h3' : (0 : ℝ) ≤ p.2.2 := by exact_mod_cast h3
  rcases h2.eq_or_lt with h5 | h5
  · have h6 : (0 : ℝ) < p.2.2 := by exact_mod_cast (by omega : (0 : ℤ) < p.2.2)
    positivity
  · have h6 : (0 : ℝ) < p.2.1 := by exact_mod_cast h5
    positivity

theorem Tab.evalU {τ : Tab} (h : τ.ok P k = true)
    (hl : ∀ h < (P.sec k).N, ((P.sec k).var h).isLine P.L = true) (x : Fin (P.sec k).N → ℝ) :
    PolyL.eval x τ.U =
      (loopBlock (((P.sec k).form P.L t).Q (mellinZeroExtend (P.sec k).lines x))).det ∧
    wEval (τ.coeff t) τ.polyU x = PolyL.eval x τ.U := by
  constructor
  · have h' := h
    simp only [Tab.ok, Bool.and_eq_true] at h'
    have h1 := PolyL.eval_isZero (x := x) h'.2.1
    rw [PolyL.eval_add, eval_neg_map τ.U fun c => c, PolyL.eval_det] at h1
    have h2 : PolyL.eval x τ.U = (τ.U.map fun p => (p.2 : ℝ) * mono p.1 x).sum := rfl
    rw [h2, ← sub_eq_zero, ← neg_sub, neg_eq_zero, sub_eq_add_neg, ← h1]
    congr 2
    ext i j
    exact (Sec.entry_eval (t := t) hl x i.castSucc j.castSucc).symm
  · rw [wEval, Tab.polyU, List.map_map, PolyL.eval]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    have h1 := Tab.coeff_eq (t := t) h (p := (p.1, p.2, 0))
      (List.mem_append_left _ (List.mem_map.2 ⟨p, hp, rfl⟩))
    simp only [Function.comp_apply]
    rw [h1]
    simp

theorem Tab.evalΦ {τ : Tab} (h : τ.ok P k = true)
    (hl : ∀ h < (P.sec k).N, ((P.sec k).var h).isLine P.L = true) (x : Fin (P.sec k).N → ℝ) :
    wEval (τ.coeff t) τ.polyΦ x =
      PolyL.eval x τ.U * ∑ i, x i * ((P.sec k).form P.L t).m ((P.sec k).lines i) +
        P.sq t * (((P.sec k).form P.L t).Q (mellinZeroExtend (P.sec k).lines x)).det := by
  have h1 : wEval (τ.coeff t) τ.polyΦ x = (τ.Φ.map fun p => (p.2.1 : ℝ) * mono p.1 x).sum +
      (τ.Φ.map fun p => (p.2.2 : ℝ) * mono p.1 x).sum * t := by
    rw [wEval, Tab.polyΦ, List.map_map, ← List.sum_map_mul_right, ← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    have h1 := Tab.coeff_eq (t := t) h (p := p) (List.mem_append_right _ hp)
    simp only [Function.comp_apply]
    rw [h1]
    ring
  have h2 : (of fun i j : Fin (P.L + 1) => PolyL.eval x ((P.sec k).entry i j)) =
      ((P.sec k).form P.L t).Q (mellinZeroExtend (P.sec k).lines x) := by
    ext i j
    exact Sec.entry_eval hl x i j
  have h3 : ∑ i, x i * ((P.sec k).form P.L t).m ((P.sec k).lines i) =
      ∑ i : Fin (P.sec k).N, (((P.sec k).var i).a : ℝ) * x i +
        (∑ i : Fin (P.sec k).N, (((P.sec k).var i).b : ℝ) * x i) * t := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h4 : ((P.sec k).form P.L t).m ((P.sec k).lines i) =
      ((P.sec k).var i).a + ((P.sec k).var i).b * t := rfl
    rw [h4]
    ring
  simp only [Tab.ok, Bool.and_eq_true] at h
  have h5 := PolyL.eval_isZero (x := x) h.2.2.1
  have h6 := PolyL.eval_isZero (x := x) h.2.2.2
  rw [PolyL.eval_add, PolyL.eval_add, PolyL.eval_mul, PolyL.eval_scale, PolyL.eval_det, h2,
    PolyL.eval_linear, mono_nil, eval_neg_map τ.Φ Prod.fst] at h5
  rw [PolyL.eval_add, PolyL.eval_add, PolyL.eval_mul, PolyL.eval_scale, PolyL.eval_det, h2,
    PolyL.eval_linear, mono_nil, eval_neg_map τ.Φ Prod.snd] at h6
  rw [h1, h3, Prob.sq]
  linear_combination -h5 - t * h6

/-- **The data of a sector from its table and its rows.** -/
noncomputable def Sec.family {τ : Tab} {U : List (List ℤ)} {w : List ℕ} {h : ℕ}
    {C : List (List ℤ × List (List ℤ))}
    (h₁ : FacetFamily.Ok (P.sec k).N (τ.polyU ++ τ.polyΦ) U (wOf _ w) h (P.L + 1) C)
    (h₂ : τ.polyU ≠ [] ∧ (∀ t ∈ τ.polyU, ∑ i : Fin (P.sec k).N, t.1.getD i 0 = P.L) ∧
      (∀ t ∈ τ.polyΦ, ∑ i : Fin (P.sec k).N, t.1.getD i 0 = P.L + 1) ∧
      rowOf (P.sec k).N (fun j => bif Nat.beq j (P.sec k).N then ((P.L + 1 : ℕ) : ℤ) else -1) ∈ U)
    (h₃ : τ.ok P k = true) (hl : ((P.sec k).form P.L t).Lines (P.sec k).lines (P.sq t))
    (hl' : ∀ h < (P.sec k).N, ((P.sec k).var h).isLine P.L = true) (ht : 0 < t) :
    ((P.sec k).form P.L t).Family (P.sec k).lines (P.sq t) := by
  let W : WeightFamily (P.sec k).N :=
    { F := FacetFamily.ofCheck (τ.polyU ++ τ.polyΦ) U (wOf _ w) h (P.L + 1) C h₁
      c := τ.coeff t
      pos := fun _ he => Tab.coeff_pos h₃ ht he }
  let S : W.Split := { FacetFamily.Split.ofCheck (F := W.F) P.L τ.polyU τ.polyΦ
    ⟨.refl _, rfl, h₂⟩ with }
  exact
    { W := W
      S := S
      l_eq := rfl
      evalU := fun x _ => by
        obtain ⟨h4, h5⟩ := Tab.evalU (t := t) h₃ hl' x
        exact h4.symm.trans h5.symm
      evalΦ := fun x hx => by
        obtain ⟨h4, h5⟩ := Tab.evalU (t := t) h₃ hl' x
        have h6 : (loopBlock (((P.sec k).form P.L t).Q
            (mellinZeroExtend (P.sec k).lines x))).det ≠ 0 := (hl.mem_dom (mem_orth.1 hx)).ne'
        have h7 := det_loopBlock_mul_schur
          (GaussForm.isSymm_Q hl.symm (mellinZeroExtend (P.sec k).lines x)) h6
        refine Eq.trans ?_ (Tab.evalΦ h₃ hl' x).symm
        rw [h4, ← h7]
        ring }

/-- **Every label of the sector has a value.** -/
theorem Prob.fine_of_check {τ : Tab} {U : List (List ℤ)} {w : List ℕ} {h : ℕ}
    {C : List (List ℤ × List (List ℤ))} {D : ℤ} {A : List (List ℤ)}
    (h₀ : (P.sec k).ok P.L D A = true)
    (h₁ : FacetFamily.Ok (P.sec k).N (τ.polyU ++ τ.polyΦ) U (wOf _ w) h (P.L + 1) C)
    (h₂ : τ.polyU ≠ [] ∧ (∀ t ∈ τ.polyU, ∑ i : Fin (P.sec k).N, t.1.getD i 0 = P.L) ∧
      (∀ t ∈ τ.polyΦ, ∑ i : Fin (P.sec k).N, t.1.getD i 0 = P.L + 1) ∧
      rowOf (P.sec k).N (fun j => bif Nat.beq j (P.sec k).N then ((P.L + 1 : ℕ) : ℤ) else -1) ∈ U)
    (h₃ : τ.ok P k = true) (hd : Irr d) (ht : 0 < t) : P.Fine d t k := by
  have hl := Sec.lines_of_check (s := P.sq t) h₀ ht.le
  simp only [Sec.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h₀
  exact ⟨hl, (Sec.family h₁ h₂ h₃ hl h₀.1 ht).valued hl hd⟩

/-- The case of an external square that is not negative. -/
theorem Prob.fine_of_ok {τ : Tab} {U : List (List ℤ)} {w : List ℕ} {h : ℕ}
    {C : List (List ℤ × List (List ℤ))} {D : ℤ} {A : List (List ℤ)}
    (h₀ : (P.sec k).ok P.L D A = true)
    (h₁ : FacetFamily.Ok (P.sec k).N (τ.polyU ++ τ.polyΦ) U (wOf _ w) h (P.L + 1) C)
    (h₂ : τ.polyU ≠ [] ∧ (∀ t ∈ τ.polyU, ∑ i : Fin (P.sec k).N, t.1.getD i 0 = P.L) ∧
      (∀ t ∈ τ.polyΦ, ∑ i : Fin (P.sec k).N, t.1.getD i 0 = P.L + 1) ∧
      rowOf (P.sec k).N (fun j => bif Nat.beq j (P.sec k).N then ((P.L + 1 : ℕ) : ℤ) else -1) ∈ U)
    (h₃ : τ.ok P k = true) (hd : Irr d) (ht : 0 < t) (_ : 0 ≤ P.sq t) : P.Fine d t k :=
  Prob.fine_of_check h₀ h₁ h₂ h₃ hd ht

end QED.DimReg.GaussCert
