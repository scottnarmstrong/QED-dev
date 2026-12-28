/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.LineSector
public import QED.DimReg.NumExps
import Mathlib.Tactic.Linarith

/-!
# The monomials with given numerators, as computable lists

`Prob.mons` lists the monomials of the two polynomials of a family that contain given numerators and
lines from a given list. The test `Sec.occ` for a monomial computes determinants of integers.

* `Sec.exists_occ`: every exponent of the sum of the two polynomials passes the test for some choice
  of the two linear forms of each variable;
* `Sec.occ_perm`, `Sec.occ_map`, `Sec.occ_flip`: the test does not depend on the order of the
  variables, on the choice for a line, or on the exchange of all choices;
* `Prob.exists_mem_mons`: **the lists are complete**.
-/

@[expose] public section

open Matrix Finset QED.DimReg.LineCone QED.DimReg.GaussForm QED.DimReg.NumExps QED.DimReg.PolyJet

namespace QED.DimReg.GaussCert

/-- The rows of a list of variables, cut to `n` columns. Each variable comes with the choice of one
of its two linear forms; `o = false` gives the other form. -/
def Sec.rowsL (S : Sec) (n : ℕ) (o : Bool) (q : List (ℕ × Bool)) : List (List ℤ) :=
  q.map fun i => (List.range n).map fun j =>
    (bif i.2 == o then (S.var i.1).u else (S.var i.1).v).getD j 0

/-- The product of the two determinants of a list of variables. -/
def Sec.minZ (S : Sec) (n : ℕ) (q : List (ℕ × Bool)) : ℤ :=
  let a := detL n (S.rowsL n true q)
  bif isZ a then 0 else a * detL n (S.rowsL n false q)

/-- The sums of the constants of the variables, times the products of the determinants of the other
variables; `pre` are the variables before. -/
def Sec.massZ (S : Sec) (L : ℕ) : List (ℕ × Bool) → List (ℕ × Bool) → ℤ × ℤ
  | _, [] => (0, 0)
  | pre, i :: suf =>
    let t := Sec.massZ S L (pre ++ [i]) suf
    bif isZ (S.var i.1).a && isZ (S.var i.1).b then t
    else
      let d := S.minZ L (pre ++ suf)
      ((S.var i.1).a * d + t.1, (S.var i.1).b * d + t.2)

/-- Whether the product of a list of variables can occur in the first polynomial (`ty = false`, `L`
variables) or in the second one (`ty = true`, `L + 1` variables). -/
def Sec.occ (S : Sec) (L : ℕ) (ty : Bool) (q : List (ℕ × Bool)) : Bool :=
  bif ty then
    let t := S.massZ L [] q
    !isZ (t.1 - S.minZ (L + 1) q) || !isZ t.2
  else !isZ (S.minZ L q)

/-- All lists of `n` elements of a list in its order, with repetitions. -/
def multis : List ℕ → ℕ → List (List ℕ)
  | [], n => bif Nat.beq n 0 then [[]] else []
  | i :: l, n => (List.range (n + 1)).flatMap fun j =>
      (multis l (n - j)).map fun q => List.replicate j i ++ q

/-- All choices of the forms of a list of variables. -/
def orients : List ℕ → List (List (ℕ × Bool))
  | [] => [[]]
  | i :: l => (orients l).flatMap fun s => [(i, true) :: s, (i, false) :: s]

/-- All choices of the forms with the first form for the first variable. -/
def orientsT : List ℕ → List (List (ℕ × Bool))
  | [] => [[]]
  | i :: l => (orients l).map fun s => (i, true) :: s

/-- The number of the variables of a monomial of the first or the second polynomial. -/
def degT (L : ℕ) (ty : Bool) : ℕ := bif ty then L + 1 else L

/-- The lines of the monomials with the numerators `z`: each is a list of lines from `ls`. -/
def Prob.mons (P : Prob) (k : ℕ) (ls z : List ℕ) (ty : Bool) : List (List ℕ) :=
  bif Nat.blt (degT P.L ty) z.length then [] else
    (multis ls (degT P.L ty - z.length)).filter fun q =>
      (orientsT z).any fun s => (P.sec k).occ P.L ty (q.map (fun i => (i, true)) ++ s)

/-! ### The test and the coefficients -/

variable {S : Sec} {L n : ℕ}

/-- The first `n` entries of one of the two forms of a variable. -/
def Sec.col (S : Sec) (n : ℕ) (o : Bool) (i : ℕ × Bool) (j : Fin n) : ℝ :=
  ((bif i.2 == o then (S.var i.1).u else (S.var i.1).v).getD j 0 : ℤ)

theorem Sec.minZ_ofFn (q : Fin n → ℕ × Bool) :
    ((S.minZ n (List.ofFn q) : ℤ) : ℝ) = two (S.col n true) (S.col n false) q := by
  have h1 (o : Bool) : ((detL n (S.rowsL n o (List.ofFn q)) : ℤ) : ℝ) =
      (of fun k => S.col n o (q k)).det := by
    have h2 : S.rowsL n o (List.ofFn q) = List.ofFn fun k => List.ofFn
        ((of fun (k : Fin n) (j : Fin n) => (bif (q k).2 == o then (S.var (q k).1).u
          else (S.var (q k).1).v).getD j 0) k) := by
      rw [Sec.rowsL, List.map_ofFn]
      congr 1
      funext k
      refine List.ext_getElem (by simp) fun j _ _ => ?_
      simp
    rw [h2, detL_eq, Int.cast_det]
    rfl
  rw [two, ← h1, ← h1, Sec.minZ, isZ_eq]
  by_cases h2 : detL n (S.rowsL n true (List.ofFn q)) = 0
  · simp [h2]
  · simp [h2]

theorem Sec.massZ_ofFn (S : Sec) (L : ℕ) {M : ℕ} : ∀ (pre : List (ℕ × Bool))
    (q : Fin M → ℕ × Bool), S.massZ L pre (List.ofFn q) =
      (∑ j : Fin M, (S.var (q j).1).a * S.minZ L (pre ++ (List.ofFn q).eraseIdx j),
        ∑ j : Fin M, (S.var (q j).1).b * S.minZ L (pre ++ (List.ofFn q).eraseIdx j)) := by
  induction M with
  | zero => intro pre q; simp [Sec.massZ]
  | succ M ih =>
    intro pre q
    have h1 := ih (pre ++ [q 0]) fun k => q k.succ
    have h3 (j : Fin M) : pre ++ (List.ofFn q).eraseIdx (j.succ : Fin _) =
        pre ++ [q 0] ++ (List.ofFn fun k => q k.succ).eraseIdx j := by
      rw [List.ofFn_succ]
      simp
    have h4 : pre ++ (List.ofFn q).eraseIdx ((0 : Fin (M + 1)) : ℕ) =
        pre ++ List.ofFn fun k => q k.succ := by
      rw [List.ofFn_succ]
      simp
    simp only [Fin.sum_univ_succ, h3, h4]
    rw [List.ofFn_succ, Sec.massZ]
    simp only [h1, isZ_eq]
    by_cases h5 : (S.var (q 0).1).a = 0 ∧ (S.var (q 0).1).b = 0
    · simp [h5.1, h5.2]
    · have h6 : (decide ((S.var (q 0).1).a = 0) && decide ((S.var (q 0).1).b = 0)) = false := by
        rw [← Bool.decide_and]
        exact decide_eq_false h5
      rw [h6, Bool.cond_false]

theorem Sec.cut_col (o : Bool) : cut (S.col (L + 1) o) = S.col L o := rfl

/-- The two integers of the test for the second polynomial. -/
theorem Sec.massZ_cast (q : Fin (L + 1) → ℕ × Bool) :
    (((S.massZ L [] (List.ofFn q)).1 - S.minZ (L + 1) (List.ofFn q) : ℤ) : ℝ) =
        coeffT (S.col (L + 1) true) (S.col (L + 1) false) (fun i => ((S.var i.1).a : ℝ)) q ∧
      (((S.massZ L [] (List.ofFn q)).2 : ℤ) : ℝ) =
        coeffT (S.col (L + 1) true) (S.col (L + 1) false) (fun i => ((S.var i.1).b : ℝ)) q +
          two (S.col (L + 1) true) (S.col (L + 1) false) q := by
  have h1 (j : Fin (L + 1)) : ((S.minZ L ([] ++ (List.ofFn q).eraseIdx j) : ℤ) : ℝ) =
      two (S.col L true) (S.col L false) (q ∘ j.succAbove) := by
    rw [List.nil_append, eraseIdx_ofFn, Sec.minZ_ofFn]
    rfl
  rw [Sec.massZ_ofFn]
  constructor
  · push_cast
    simp only [h1, Sec.minZ_ofFn, coeffT, Sec.cut_col]
  · push_cast
    simp only [h1, coeffT, Sec.cut_col, sub_add_cancel]

/-- The test in terms of the coefficients. -/
theorem Sec.occ_false (q : Fin L → ℕ × Bool) : S.occ L false (List.ofFn q) = true ↔
    two (S.col L true) (S.col L false) q ≠ 0 := by
  rw [← Sec.minZ_ofFn, Sec.occ, Bool.cond_false, isZ_eq]
  simp

theorem Sec.occ_true (q : Fin (L + 1) → ℕ × Bool) : S.occ L true (List.ofFn q) = true ↔
    coeffT (S.col (L + 1) true) (S.col (L + 1) false) (fun i => ((S.var i.1).a : ℝ)) q ≠ 0 ∨
      coeffT (S.col (L + 1) true) (S.col (L + 1) false) (fun i => ((S.var i.1).b : ℝ)) q +
        two (S.col (L + 1) true) (S.col (L + 1) false) q ≠ 0 := by
  obtain ⟨h1, h2⟩ := S.massZ_cast q
  rw [← h1, ← h2, Int.cast_ne_zero, Int.cast_ne_zero]
  simp only [Sec.occ, Bool.cond_true, isZ_eq, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, ne_eq]

/-- **Every exponent passes the test** for some choice of the forms. -/
theorem Sec.exists_occ {t : ℝ} {β : Fin (S.N + S.M) →₀ ℕ}
    (hβ : β ∈ (total (S.form L t).polyU ((S.form L t).phi (-1))).support) :
    ∃ (ty : Bool) (q : Fin (degT L ty) → Fin (S.N + S.M) × Bool),
      S.occ L ty (List.ofFn fun k => (((q k).1 : ℕ), (q k).2)) = true ∧ β = expT Prod.fst q := by
  let u (h : Fin (S.N + S.M)) (j : Fin (L + 1)) : ℝ := ((S.var h).u.getD j 0 : ℤ)
  let v (h : Fin (S.N + S.M)) (j : Fin (L + 1)) : ℝ := ((S.var h).v.getD j 0 : ℤ)
  have hs (o : Bool) (i : Fin (S.N + S.M) × Bool) :
      side o u v i = S.col (L + 1) o ((i.1 : ℕ), i.2) := by
    funext j
    simp only [side, Sec.col, u, v]
    cases i.2 == o <;> rfl
  rcases mem_support_total (u := u) (v := v) (fun h i j => by
      rw [Sec.form_apply, Var.mat]
      push_cast
      rfl) hβ with ⟨q, h1, h2⟩ | ⟨q, h1, h2⟩
  · refine ⟨false, q, ?_, h2⟩
    refine (Sec.occ_false (L := L) fun k => (((q k).1 : ℕ), (q k).2)).2 fun h3 => h1 ?_
    rw [← h3]
    exact two_congr (fun k => funext fun j => congrFun (hs true (q k)) j.castSucc)
      fun k => funext fun j => congrFun (hs false (q k)) j.castSucc
  · refine ⟨true, q, ?_, h2⟩
    refine (Sec.occ_true (L := L) fun k => (((q k).1 : ℕ), (q k).2)).2 ?_
    by_contra! h3
    refine h1 ?_
    rw [coeffT_congr (A' := S.col (L + 1) true) (B' := S.col (L + 1) false)
      (m' := fun i => ((S.var i.1).a : ℝ) + (S.var i.1).b * t)
      (q' := fun k => (((q k).1 : ℕ), (q k).2)) (fun k => hs true _) (fun k => hs false _)
      (fun k => rfl), coeffT_affine, h3.1, h3.2]
    ring

/-! ### Invariance of the test -/

theorem card_eq_count {α : Type*} [DecidableEq α] (f : Fin n → α) (a : α) :
    Fintype.card {i // f i = a} = (List.ofFn f).count a := by
  rw [Fintype.card_subtype, ← Multiset.coe_count, ← Fin.univ_val_map, Multiset.count_map]
  simp only [Finset.card, Finset.filter_val, eq_comm]

/-- Two tuples with the same elements differ by a permutation. -/
theorem exists_perm_of_ofFn {α : Type*} [DecidableEq α] {f g : Fin n → α}
    (h : (List.ofFn f).Perm (List.ofFn g)) : ∃ σ : Equiv.Perm (Fin n), f = g ∘ σ := by
  let e (a : α) : {i // f i = a} ≃ {i // g i = a} :=
    Fintype.equivOfCardEq (by rw [card_eq_count, card_eq_count, h.count_eq])
  exact ⟨Equiv.ofFiberEquiv e, funext fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

theorem exists_ofFn {α : Type*} {l : List α} (h : l.length = n) :
    ∃ f : Fin n → α, l = List.ofFn f := by
  subst h
  exact ⟨fun k => l[k], (List.ofFn_getElem).symm⟩

theorem Sec.occ_perm {ty : Bool} {q q' : List (ℕ × Bool)} (h : q.Perm q')
    (hq : q.length = degT L ty) : S.occ L ty q = S.occ L ty q' := by
  obtain ⟨f, rfl⟩ := exists_ofFn hq
  obtain ⟨g, rfl⟩ := exists_ofFn (h.length_eq.symm.trans hq)
  obtain ⟨σ, rfl⟩ := exists_perm_of_ofFn h
  rw [Bool.eq_iff_iff]
  cases ty with
  | false =>
    change Fin L → _ at g
    change Equiv.Perm (Fin L) at σ
    refine (Sec.occ_false (L := L) (g ∘ σ)).trans (Iff.trans ?_ (Sec.occ_false g).symm)
    exact iff_of_eq (congrArg (· ≠ 0) (two_perm _ _ g σ))
  | true =>
    change Fin (L + 1) → _ at g
    change Equiv.Perm (Fin (L + 1)) at σ
    refine (Sec.occ_true (L := L) (g ∘ σ)).trans (Iff.trans ?_ (Sec.occ_true g).symm)
    exact iff_of_eq (congrArg₂ (fun x y => x ≠ 0 ∨ y ≠ 0) (coeffT_perm _ _ _ g σ)
      (congrArg₂ (· + ·) (coeffT_perm _ _ _ g σ) (two_perm _ _ g σ)))

/-- Another choice of the forms for the lines. -/
theorem Sec.occ_map {ty : Bool} {φ : ℕ × Bool → ℕ × Bool}
    (hφ : ∀ i, (φ i).1 = i.1 ∧ ((φ i).2 = i.2 ∨ (S.var i.1).u = (S.var i.1).v))
    {q : List (ℕ × Bool)} (hq : q.length = degT L ty) :
    S.occ L ty (q.map φ) = S.occ L ty q := by
  obtain ⟨f, rfl⟩ := exists_ofFn hq
  have h1 (n : ℕ) (o : Bool) (i : ℕ × Bool) : S.col n o (φ i) = S.col n o i := by
    funext j
    obtain ⟨h1, h2⟩ := hφ i
    simp only [Sec.col, h1]
    rcases h2 with h2 | h2
    · rw [h2]
    · rw [h2, Bool.cond_self, Bool.cond_self]
  rw [List.map_ofFn, Bool.eq_iff_iff]
  cases ty with
  | false =>
    change Fin L → _ at f
    refine (Sec.occ_false _).trans (Iff.trans ?_ (Sec.occ_false f).symm)
    exact iff_of_eq (congrArg (· ≠ 0) (two_congr (fun k => h1 _ _ _) fun k => h1 _ _ _))
  | true =>
    change Fin (L + 1) → _ at f
    refine (Sec.occ_true _).trans (Iff.trans ?_ (Sec.occ_true f).symm)
    exact iff_of_eq (congrArg₂ (fun x y => x ≠ 0 ∨ y ≠ 0)
      (coeffT_congr (fun k => h1 _ _ _) (fun k => h1 _ _ _) fun k =>
        congrArg (fun i => ((S.var i).a : ℝ)) (hφ (f k)).1)
      (congrArg₂ (· + ·)
        (coeffT_congr (fun k => h1 _ _ _) (fun k => h1 _ _ _) fun k =>
          congrArg (fun i => ((S.var i).b : ℝ)) (hφ (f k)).1)
        (two_congr (fun k => h1 _ _ _) fun k => h1 _ _ _)))

/-- The exchange of the two forms of all variables. -/
theorem Sec.occ_flip {ty : Bool} {q : List (ℕ × Bool)} (hq : q.length = degT L ty) :
    S.occ L ty (q.map fun i => (i.1, !i.2)) = S.occ L ty q := by
  obtain ⟨f, rfl⟩ := exists_ofFn hq
  have h1 (n : ℕ) (o : Bool) (i : ℕ × Bool) : S.col n o (i.1, !i.2) = S.col n (!o) i := by
    funext j
    simp only [Sec.col]
    cases i.2 <;> cases o <;> rfl
  rw [List.map_ofFn, Bool.eq_iff_iff]
  cases ty with
  | false =>
    change Fin L → _ at f
    refine (Sec.occ_false _).trans (Iff.trans ?_ (Sec.occ_false f).symm)
    exact iff_of_eq (congrArg (· ≠ 0)
      ((two_congr (fun k => h1 _ true _) fun k => h1 _ false _).trans (two_swap _ _ _)))
  | true =>
    change Fin (L + 1) → _ at f
    refine (Sec.occ_true _).trans (Iff.trans ?_ (Sec.occ_true f).symm)
    exact iff_of_eq (congrArg₂ (fun x y => x ≠ 0 ∨ y ≠ 0)
      ((coeffT_congr (fun k => h1 _ true _) (fun k => h1 _ false _) fun k => rfl).trans
        (coeffT_swap _ _ _ _))
      (congrArg₂ (· + ·)
        ((coeffT_congr (fun k => h1 _ true _) (fun k => h1 _ false _) fun k => rfl).trans
          (coeffT_swap _ _ _ _))
        ((two_congr (fun k => h1 _ true _) fun k => h1 _ false _).trans (two_swap _ _ _))))

/-! ### Completeness -/

theorem exists_mem_multis : ∀ (ls b : List ℕ), (∀ i ∈ b, i ∈ ls) →
    ∃ b' ∈ multis ls b.length, b'.Perm b
  | [], b, h => by
    obtain rfl : b = [] := List.eq_nil_iff_forall_not_mem.2 fun i hi => by simpa using h i hi
    exact ⟨[], by simp [multis], .refl _⟩
  | i :: ls, b, h => by
    let c := b.filter fun j => decide (j ≠ i)
    have h1 : (List.replicate (b.count i) i ++ c).Perm b := by
      have h2 := List.filter_append_perm (fun j => decide (j = i)) b
      have h3 : b.filter (fun j => decide (j = i)) = List.replicate (b.count i) i :=
        List.filter_eq i
      rw [h3] at h2
      simpa only [c, decide_not] using h2
    obtain ⟨b', h2, h3⟩ := exists_mem_multis ls c fun j hj => by
      obtain ⟨h4, h5⟩ := List.mem_filter.1 hj
      exact (List.mem_cons.1 (h j h4)).resolve_left (by simpa using h5)
    refine ⟨List.replicate (b.count i) i ++ b', ?_, (h3.append_left _).trans h1⟩
    have h4 := h1.length_eq
    rw [List.length_append, List.length_replicate] at h4
    rw [multis, List.mem_flatMap]
    refine ⟨b.count i, List.mem_range.2 (by omega), List.mem_map.2 ⟨b', ?_, rfl⟩⟩
    rwa [show b.length - b.count i = c.length by omega]

theorem mem_orients (s : List (ℕ × Bool)) : s ∈ orients (s.map Prod.fst) := by
  induction s with
  | nil => simp [orients]
  | cons i s ih =>
    rw [List.map_cons, orients, List.mem_flatMap]
    refine ⟨s, ih, ?_⟩
    obtain ⟨i, _ | _⟩ := i <;> simp

/-- A permutation of the images lifts to a permutation of the list. -/
theorem exists_perm_of_map {α γ : Type*} {f : α → γ} {l : List α} {m : List γ}
    (h : (l.map f).Perm m) : ∃ l' : List α, l'.Perm l ∧ l'.map f = m := by
  obtain ⟨l', h2, h3⟩ := (iff_of_eq (congrFun (congrFun (List.eq_map_comp_perm f) m) l)).2 h.symm
  exact ⟨l', h3, h2.symm⟩

variable {P : Prob} {k : ℕ}

/-- **The lists of monomials are complete**: a monomial that passes the test, with the lines `b` and
the numerators `z`, is in the list, up to the order of the lines. -/
theorem Prob.exists_mem_mons {ls z b : List ℕ} {ty : Bool} {q : List (ℕ × Bool)}
    (hq : q.length = degT P.L ty) (h : (P.sec k).occ P.L ty q = true)
    (hb : (q.map Prod.fst).Perm (b ++ z)) (hls : ∀ i ∈ b, i ∈ ls)
    (hl : ∀ i ∈ ls, ((P.sec k).var i).u = ((P.sec k).var i).v) :
    ∃ b' ∈ P.mons k ls z ty, b'.Perm b := by
  classical
  obtain ⟨b', h1, h2⟩ := exists_mem_multis ls b hls
  obtain ⟨q', h3, h4⟩ := exists_perm_of_map (hb.trans (h2.symm.append_right z))
  have hq' : q'.length = degT P.L ty := h3.length_eq.trans hq
  have h5 : (P.sec k).occ P.L ty q' = true := (Sec.occ_perm h3 hq').trans h
  -- the first form for each line
  let φ (i : ℕ × Bool) : ℕ × Bool :=
    if ((P.sec k).var i.1).u = ((P.sec k).var i.1).v then (i.1, true) else i
  have hφ (i : ℕ × Bool) : (φ i).1 = i.1 ∧
      ((φ i).2 = i.2 ∨ ((P.sec k).var i.1).u = ((P.sec k).var i.1).v) := by
    simp only [φ]
    split_ifs with h6
    · exact ⟨rfl, .inr h6⟩
    · exact ⟨rfl, .inl rfl⟩
  have hlen : b.length + z.length = degT P.L ty := by
    rw [← List.length_append, ← hb.length_eq, List.length_map, hq]
  -- a choice with the first form of the first numerator
  have key : ∀ q' : List (ℕ × Bool), q'.map Prod.fst = b' ++ z → (P.sec k).occ P.L ty q' = true →
      ∃ s, (P.sec k).occ P.L ty (b'.map (fun i => (i, true)) ++ s) = true ∧ s.map Prod.fst = z ∧
        s = (q'.drop b'.length).map φ := by
    intro q' h4 h5
    have hq' : q'.length = degT P.L ty := by
      rw [← List.length_map (f := Prod.fst), h4, List.length_append, h2.length_eq, hlen]
    refine ⟨(q'.drop b'.length).map φ, ?_, ?_, rfl⟩
    · have h6 : (q'.take b'.length).map φ = b'.map fun i => (i, true) := by
        have h7 : (q'.take b'.length).map Prod.fst = b' := by
          rw [List.map_take, h4, List.take_left]
        refine Eq.trans ?_ (congrArg (List.map fun i => (i, true)) h7)
        rw [List.map_map]
        refine List.map_congr_left fun i hi => ?_
        have h8 : i.1 ∈ b' := h7 ▸ List.mem_map_of_mem hi
        simp only [φ, hl i.1 (hls _ (h2.subset h8)), ite_true, Function.comp_apply]
      rw [← h6, ← List.map_append, List.take_append_drop, Sec.occ_map hφ hq']
      exact h5
    · rw [List.map_map, show Prod.fst ∘ φ = Prod.fst from funext fun i => (hφ i).1, List.map_drop,
        h4, List.drop_left]
  have hmem {s : List (ℕ × Bool)} (h6 : s ∈ orientsT z)
      (h7 : (P.sec k).occ P.L ty (b'.map (fun i => (i, true)) ++ s) = true) :
      b' ∈ P.mons k ls z ty := by
    have h8 : Nat.blt (degT P.L ty) z.length = false := by
      rw [← Bool.not_eq_true, Nat.blt_eq]
      omega
    rw [Prob.mons, h8, Bool.cond_false, List.mem_filter, List.any_eq_true,
      show degT P.L ty - z.length = b.length by omega]
    exact ⟨h1, s, h6, h7⟩
  refine ⟨b', ?_, h2⟩
  obtain ⟨s, h6, h7, h8⟩ := key q' h4 h5
  cases hz : z with
  | nil =>
    rw [hz, List.map_eq_nil_iff] at h7
    subst h7
    exact hz ▸ hmem (by rw [hz]; simp [orientsT]) h6
  | cons a z' =>
    -- the case that the first numerator has its first form
    have h9 {s : List (ℕ × Bool)} (h7 : s.map Prod.fst = z) (h9 : ∃ s', s = (a, true) :: s') :
        s ∈ orientsT z := by
      obtain ⟨s', rfl⟩ := h9
      rw [hz, List.map_cons, List.cons.injEq] at h7
      rw [hz, orientsT, List.mem_map]
      exact ⟨s', h7.2 ▸ mem_orients s', rfl⟩
    rw [← hz]
    rw [hz] at h7
    obtain ⟨⟨a', o⟩, s', hs, ha, -⟩ := List.map_eq_cons_iff.1 h7
    obtain rfl : a' = a := ha
    cases o with
    | true => exact hmem (h9 (h7.trans hz.symm) ⟨s', hs⟩) h6
    | false =>
      obtain ⟨s₁, h10, h11, h12⟩ := key ((b'.map (fun i => (i, true)) ++ s).map
        fun i => (i.1, !i.2)) (by
          rw [List.map_map, List.map_append, List.map_map, hz, ← h7]
          congr 1
          exact List.map_id b') (by
          rw [Sec.occ_flip, h6]
          rw [List.length_append, List.length_map, h2.length_eq, ← List.length_map (f := Prod.fst)
            (as := s), h7, ← hz, hlen])
      refine hmem (h9 h11 ?_) h10
      rw [h12, hs, List.map_append, List.drop_left' (by simp)]
      refine ⟨s'.map fun i => φ (i.1, !i.2), ?_⟩
      simp only [List.map_cons, Bool.not_false, List.map_map]
      congr 1
      simp only [φ]
      split_ifs <;> rfl

end QED.DimReg.GaussCert

end
