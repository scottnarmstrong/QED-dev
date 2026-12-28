/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.LineStored

/-!
# The monomials with one numerator from a table of minors

A monomial with the numerator `a` occurs if a sum of products of determinants is not zero. The row
of `a` is the first row in each of them, so each determinant is the alternating sum of the entries
of this row times minors which only depend on the lines. The minors are computed once for a family.

* `dotS`, `detL_cons`: **the expansion of a determinant along the first row**;
* `Sec.cofW`, `Sec.cofs`: the minors for a list of lines, and with a massive line removed;
* `Sec.occ_false_cons`, `Sec.occ_true_cons`: the two tests for a monomial, with the minors;
* `Sec.Table`, `Prob.Stored.of_table`: **the stored lists for one numerator** from the tables.
-/

@[expose] public section

open Matrix Finset QED.DimReg.LineCone QED.DimReg.GaussForm QED.DimReg.NumExps QED.DimReg.PolyJet

namespace QED.DimReg.GaussCert

/-! ### The expansion along the first row -/

/-- The alternating sum of the products of the entries; `s` is the sign of the first one. -/
def dotS : Bool → List ℤ → List ℤ → ℤ
  | _, [], _ => 0
  | _, _ :: _, [] => 0
  | s, a :: l, b :: m => bif isZ a || isZ b then dotS (!s) l m else
      (bif s then a * b else -(a * b)) + dotS (!s) l m

theorem dotS_cons (s : Bool) (a b : ℤ) (l m : List ℤ) : dotS s (a :: l) (b :: m) =
    (bif s then a * b else -(a * b)) + dotS (!s) l m := by
  rw [dotS, isZ_eq, isZ_eq]
  by_cases h1 : a = 0
  · cases s <;> simp [h1]
  · by_cases h2 : b = 0
    · cases s <;> simp [h2]
    · simp [h1, h2]

theorem dotS_ofFn : ∀ {n : ℕ} (u w : Fin n → ℤ) (s : Bool), dotS s (List.ofFn u) (List.ofFn w) =
    (bif s then 1 else -1) * ∑ i : Fin n, (-1) ^ (i : ℕ) * (u i * w i)
  | 0, _, _, s => by simp [dotS]
  | n + 1, u, w, s => by
    rw [List.ofFn_succ, List.ofFn_succ, dotS_cons, dotS_ofFn, Fin.sum_univ_succ]
    have h : ∑ i : Fin n, (-1 : ℤ) ^ (i.succ : ℕ) * (u i.succ * w i.succ) =
        -∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) * (u i.succ * w i.succ) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by rw [Fin.val_succ, pow_succ]; ring
    rw [h]
    cases s
    · simp
      ring
    · simp

/-- The minors of `n` rows with `n + 1` entries: one column is removed. -/
def cofL (n : ℕ) (R : List (List ℤ)) : List ℤ :=
  (List.range (n + 1)).map fun j => detL n (R.map fun s => s.eraseIdx j)

theorem map_range_eq {α : Type*} (f : ℕ → α) (n : ℕ) :
    (List.range n).map f = List.ofFn fun j : Fin n => f j :=
  List.ext_getElem (by simp) fun j _ _ => by simp

theorem detL_cons {n : ℕ} (u : Fin (n + 1) → ℤ) (B : Fin n → Fin (n + 1) → ℤ) :
    detL (n + 1) (List.ofFn u :: List.ofFn fun k => List.ofFn (B k)) =
      dotS true (List.ofFn u) (cofL n (List.ofFn fun k => List.ofFn (B k))) := by
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := of (Fin.cons u B)
  have h1 : (List.ofFn u :: List.ofFn fun k => List.ofFn (B k)) =
      List.ofFn fun i => List.ofFn (A i) := by
    rw [List.ofFn_succ (f := fun i => List.ofFn (A i))]
    rfl
  have h2 : cofL n (List.ofFn fun k => List.ofFn (B k)) =
      List.ofFn fun j : Fin (n + 1) => (A.submatrix Fin.succ j.succAbove).det := by
    rw [cofL, map_range_eq]
    congr 1
    funext j
    rw [← detL_eq, List.map_ofFn]
    congr 2
    funext k
    exact eraseIdx_ofFn (B k) j
  rw [h2, h1, detL_eq, det_succ_row_zero, dotS_ofFn, Bool.cond_true, one_mul]
  exact sum_congr rfl fun j _ => mul_assoc _ (u j) _

/-! ### The minors of the lines -/

/-- The first `n` entries of a vector. -/
def cutL (n : ℕ) (w : List ℤ) : List ℤ := (List.range n).map fun j => w.getD j 0

/-- Lines with their first form. -/
def linesT (q : List ℕ) : List (ℕ × Bool) := q.map fun i => (i, true)

/-- The minors for a list of `n` lines with `n + 1` columns. -/
def Sec.cofW (S : Sec) (n : ℕ) (q : List ℕ) : List ℤ :=
  cofL n (q.map fun i => cutL (n + 1) (S.var i).u)

/-- The minors for the lines without one massive line, and the constants of this line. -/
def Sec.cofs (S : Sec) (n : ℕ) : List ℕ → List ℕ → List (ℤ × ℤ × List ℤ)
  | _, [] => []
  | pre, i :: suf => bif isZ (S.var i).a && isZ (S.var i).b then S.cofs n (pre ++ [i]) suf else
      ((S.var i).a, (S.var i).b, S.cofW n (pre ++ suf)) :: S.cofs n (pre ++ [i]) suf

/-- The sums of the constants times the products of the two determinants. -/
def sumC (u v : List ℤ) : List (ℤ × ℤ × List ℤ) → ℤ × ℤ
  | [] => (0, 0)
  | m :: l =>
    let p := dotS true u m.2.2 * dotS true v m.2.2
    let t := sumC u v l
    (m.1 * p + t.1, m.2.1 * p + t.2)

variable {S : Sec} {n : ℕ} {q : List ℕ}

/-- The two forms of the lines are equal. -/
def Sec.Sym (S : Sec) (q : List ℕ) : Prop := ∀ i ∈ q, (S.var i).u = (S.var i).v

theorem Sec.rowsL_lines (hs : S.Sym q) (n : ℕ) (o : Bool) :
    S.rowsL n o (linesT q) = q.map fun i => cutL n (S.var i).u := by
  rw [Sec.rowsL, linesT, List.map_map]
  refine List.map_congr_left fun i hi => ?_
  cases o
  · exact congrArg (cutL n) (hs i hi).symm
  · rfl

theorem Sec.detL_lines (hq : q.length = n) (w : List ℤ) :
    detL (n + 1) (cutL (n + 1) w :: q.map fun i => cutL (n + 1) (S.var i).u) =
      dotS true (cutL (n + 1) w) (S.cofW n q) := by
  obtain ⟨f, rfl⟩ := exists_ofFn hq
  have h1 : (List.ofFn f).map (fun i => cutL (n + 1) (S.var i).u) =
      List.ofFn fun k => List.ofFn fun j : Fin (n + 1) => (S.var (f k)).u.getD j 0 := by
    rw [List.map_ofFn]
    congr 1
    funext k
    exact map_range_eq _ _
  rw [Sec.cofW, h1, cutL, map_range_eq]
  exact detL_cons _ _

theorem mul_of_isZ (a b : ℤ) : (bif isZ a then 0 else a * b) = a * b := by
  rw [isZ_eq]
  by_cases h : a = 0 <;> simp [h]

/-- **The product of the two determinants** with the row of the numerator. -/
theorem Sec.minZ_cons (hs : S.Sym q) (hq : q.length = n) (a : ℕ) :
    S.minZ (n + 1) ((a, true) :: linesT q) = dotS true (cutL (n + 1) (S.var a).u) (S.cofW n q) *
      dotS true (cutL (n + 1) (S.var a).v) (S.cofW n q) := by
  have h (o : Bool) : S.rowsL (n + 1) o ((a, true) :: linesT q) =
      cutL (n + 1) (bif true == o then (S.var a).u else (S.var a).v) ::
        q.map fun i => cutL (n + 1) (S.var i).u := by
    rw [← S.rowsL_lines hs _ o]
    rfl
  rw [Sec.minZ, h, h, Sec.detL_lines hq, Sec.detL_lines hq]
  exact mul_of_isZ _ _

/-- The product of the two determinants of the lines only. -/
theorem Sec.minZ_lines (hs : S.Sym q) : S.minZ n (linesT q) =
    (S.cofW n q).getD n 0 * (S.cofW n q).getD n 0 := by
  have h1 : (S.cofW n q).getD n 0 = detL n (q.map fun i => cutL n (S.var i).u) := by
    rw [Sec.cofW, cofL, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (Nat.lt_succ_self n), Option.map_some, Option.getD_some, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    rw [Function.comp, cutL, cutL, List.range_succ, List.map_append,
      List.eraseIdx_append_of_length_le (by simp)]
    simp
  rw [h1, Sec.minZ, S.rowsL_lines hs, S.rowsL_lines hs]
  exact mul_of_isZ _ _

theorem linesT_append (a b : List ℕ) : linesT (a ++ b) = linesT a ++ linesT b := List.map_append

theorem Sec.massZ_cons (a : ℕ) : ∀ {pre suf : List ℕ}, S.Sym (pre ++ suf) →
    (pre ++ suf).length = n + 1 → S.massZ (n + 1) ((a, true) :: linesT pre) (linesT suf) =
      sumC (cutL (n + 1) (S.var a).u) (cutL (n + 1) (S.var a).v) (S.cofs n pre suf)
  | _, [], _, _ => rfl
  | pre, i :: suf, hs, hq => by
    have h1 : pre ++ [i] ++ suf = pre ++ i :: suf := by simp
    have ih := Sec.massZ_cons a (pre := pre ++ [i]) (suf := suf) (by rwa [h1]) (by rwa [h1])
    have h2 : S.Sym (pre ++ suf) := fun j hj => hs j <| by
      rcases List.mem_append.1 hj with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    have h3 := S.minZ_cons h2 (n := n) (by simp at hq ⊢; omega) a
    rw [linesT_append] at ih h3
    change (bif isZ (S.var i).a && isZ (S.var i).b then
      S.massZ (n + 1) ((a, true) :: linesT pre ++ [(i, true)]) (linesT suf) else
        ((S.var i).a * S.minZ (n + 1) ((a, true) :: linesT pre ++ linesT suf) +
          (S.massZ (n + 1) ((a, true) :: linesT pre ++ [(i, true)]) (linesT suf)).1,
        (S.var i).b * S.minZ (n + 1) ((a, true) :: linesT pre ++ linesT suf) +
          (S.massZ (n + 1) ((a, true) :: linesT pre ++ [(i, true)]) (linesT suf)).2)) = _
    have e1 : (a, true) :: linesT pre ++ [(i, true)] =
        (a, true) :: (linesT pre ++ linesT [i]) := rfl
    have e2 : (a, true) :: linesT pre ++ linesT suf = (a, true) :: (linesT pre ++ linesT suf) := rfl
    rw [e1, ih, e2, h3, Sec.cofs]
    cases isZ (S.var i).a && isZ (S.var i).b <;> rfl

/-! ### The two tests -/

/-- The first test, for `n` lines with the minors `W`. -/
def Sec.relF (S : Sec) (n a : ℕ) (W : List ℤ) : Bool :=
  !isZ (dotS true (cutL (n + 1) (S.var a).u) W) && !isZ (dotS true (cutL (n + 1) (S.var a).v) W)

/-- The second test, for `n + 1` lines with the minors `W`, and `ms` for the massive lines. -/
def Sec.relT (S : Sec) (n a : ℕ) (W : List ℤ) (ms : List (ℤ × ℤ × List ℤ)) : Bool :=
  let d := W.getD (n + 1) 0
  let t := sumC (cutL (n + 1) (S.var a).u) (cutL (n + 1) (S.var a).v) ms
  !isZ ((S.var a).a * (d * d) + t.1 - dotS true (cutL (n + 2) (S.var a).u) W *
      dotS true (cutL (n + 2) (S.var a).v) W) || !isZ ((S.var a).b * (d * d) + t.2)

theorem Sec.occ_false_cons (hs : S.Sym q) (hq : q.length = n) (a : ℕ) :
    S.occ (n + 1) false (linesT q ++ [(a, true)]) = S.relF n a (S.cofW n q) := by
  rw [Sec.occ_perm (q' := (a, true) :: linesT q) (List.perm_append_singleton _ _)
    (by simp [linesT, hq, degT]), Sec.occ, Bool.cond_false, S.minZ_cons hs hq, Sec.relF,
    isZ_eq, isZ_eq, isZ_eq, ← Bool.not_or, Bool.not_inj_iff, Bool.eq_iff_iff, Bool.or_eq_true,
    decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
  exact mul_eq_zero

theorem Sec.occ_true_cons (hs : S.Sym q) (hq : q.length = n + 1) (a : ℕ) :
    S.occ (n + 1) true (linesT q ++ [(a, true)]) =
      S.relT n a (S.cofW (n + 1) q) (S.cofs n [] q) := by
  have h1 : S.massZ (n + 1) [] ((a, true) :: linesT q) =
      ((S.var a).a * S.minZ (n + 1) (linesT q) + (S.massZ (n + 1) [(a, true)] (linesT q)).1,
        (S.var a).b * S.minZ (n + 1) (linesT q) + (S.massZ (n + 1) [(a, true)] (linesT q)).2) := by
    rw [Sec.massZ]
    simp only [List.nil_append]
    cases h2 : isZ (S.var a).a && isZ (S.var a).b
    · rfl
    · rw [isZ_eq, isZ_eq, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h2
      rw [h2.1, h2.2, Bool.cond_true, zero_mul, zero_add, zero_add]
  have h3 := S.massZ_cons (n := n) a (pre := []) (suf := q) hs hq
  change S.massZ (n + 1) [(a, true)] (linesT q) = _ at h3
  rw [Sec.occ_perm (q' := (a, true) :: linesT q) (List.perm_append_singleton _ _)
    (by simp [linesT, hq, degT]), Sec.occ, Bool.cond_true, h1, S.minZ_cons hs hq,
    S.minZ_lines hs, h3]
  rfl

/-! ### The tables -/

/-- **The tables of minors** of a family: for all lists of `n` lines, and of `n + 1` lines. -/
structure Sec.Table (S : Sec) (n : ℕ) (F : List (List ℕ × List ℤ))
    (T : List (List ℕ × List ℤ × List (ℤ × ℤ × List ℤ))) : Prop where
  /-- The two forms of the lines are equal. -/
  sym : S.Sym (List.range S.N)
  /-- The table for the first test. -/
  low : ((multis (List.range S.N) n).map fun q => (q, S.cofW n q)) = F
  /-- The table for the second test. -/
  high : ((multis (List.range S.N) (n + 1)).map fun q =>
    (q, S.cofW (n + 1) q, S.cofs n [] q)) = T

theorem Sec.Table.of_test {F : List (List ℕ × List ℤ)}
    {T : List (List ℕ × List ℤ × List (ℤ × ℤ × List ℤ))}
    (h : (((List.range S.N).all fun i => decide ((S.var i).u = (S.var i).v)) &&
      decide (((multis (List.range S.N) n).map fun q => (q, S.cofW n q)) = F) &&
        decide (((multis (List.range S.N) (n + 1)).map fun q =>
          (q, S.cofW (n + 1) q, S.cofs n [] q)) = T)) = true) : S.Table n F T := by
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    List.all_eq_true] at h
  exact ⟨fun i hi => of_decide_eq_true (h.1.1 i hi), h.1.2, h.2⟩

theorem of_mem_multis : ∀ {l : List ℕ} {n : ℕ} {m : List ℕ}, m ∈ multis l n →
    (∀ i ∈ m, i ∈ l) ∧ m.length = n
  | [], 0, m, h => by simp [multis] at h; simp [h]
  | [], n + 1, m, h => by simp [multis] at h
  | a :: l, n, m, h => by
    rw [multis, List.mem_flatMap] at h
    obtain ⟨j, hj, h⟩ := h
    obtain ⟨m', hm', rfl⟩ := List.mem_map.1 h
    obtain ⟨h1, h2⟩ := of_mem_multis hm'
    rw [List.mem_range] at hj
    refine ⟨fun i hi => ?_, by rw [List.length_append, List.length_replicate, h2]; omega⟩
    rcases List.mem_append.1 hi with hi | hi
    · exact List.mem_cons.2 (.inl (List.eq_of_mem_replicate hi))
    · exact List.mem_cons_of_mem _ (h1 i hi)

variable {P : Prob} {k a : ℕ} {F : List (List ℕ × List ℤ)}
  {T : List (List ℕ × List ℤ × List (ℤ × ℤ × List ℤ))}

theorem Prob.mons_one (hL : P.L = n + 1) (l : List ℕ) (ty : Bool) :
    P.mons k l [a] ty = (multis l (degT (n + 1) ty - 1)).filter fun q =>
      (P.sec k).occ (n + 1) ty (linesT q ++ [(a, true)]) := by
  have h1 : Nat.blt (degT (n + 1) ty) [a].length = false := by
    cases ty <;> exact Bool.eq_false_iff.2 fun h => by
      have := Nat.le_of_ble_eq_true h
      simp [degT] at this
  rw [Prob.mons, hL, h1, Bool.cond_false]
  refine List.filter_congr fun q _ => ?_
  simp [orientsT, orients, linesT]

/-- **The lists for one numerator** are selected from the tables. -/
theorem Prob.fullC_one (hL : P.L = n + 1) (hT : (P.sec k).Table n F T) (a : ℕ) :
    P.fullC k [a] =
      [(1, 3 * (n + 2) - (n + 1),
        [(F.filter fun r => (P.sec k).relF n a r.2).map Prod.fst]),
       (1, 3 * (n + 2) - (n + 2),
        [(T.filter fun r => (P.sec k).relT n a r.2.1 r.2.2).map Prod.fst])] := by
  have h1 : P.mons k (List.range (P.sec k).N) [a] false =
      (F.filter fun r => (P.sec k).relF n a r.2).map Prod.fst := by
    rw [P.mons_one hL, ← hT.low, List.filter_map, List.map_map]
    refine Eq.trans ?_ (List.map_id _).symm
    refine List.filter_congr fun q hq => ?_
    obtain ⟨h1, h2⟩ := of_mem_multis hq
    exact Sec.occ_false_cons (fun i hi => hT.sym i (h1 i hi)) h2 a
  have h2 : P.mons k (List.range (P.sec k).N) [a] true =
      (T.filter fun r => (P.sec k).relT n a r.2.1 r.2.2).map Prod.fst := by
    rw [P.mons_one hL, ← hT.high, List.filter_map, List.map_map]
    refine Eq.trans ?_ (List.map_id _).symm
    refine List.filter_congr fun q hq => ?_
    obtain ⟨h1, h2⟩ := of_mem_multis hq
    exact Sec.occ_true_cons (fun i hi => hT.sym i (h1 i hi)) h2 a
  simp [Prob.fullC, groups, typesL, h1, h2, hL, degT]

/-- **A stored list for one numerator** from the tables of minors. -/
theorem Prob.Stored.of_table {N : ℕ} {bs : ℕ → List (List ℕ)}
    {M : List (ℕ × ℕ × List (List (List ℕ)))} (hL : P.L = n + 1) (hT : (P.sec k).Table n F T)
    (h : (decide ([(1, 3 * (n + 2) - (n + 1),
        [(F.filter fun r => (P.sec k).relF n a r.2).map Prod.fst]),
       (1, 3 * (n + 2) - (n + 2),
        [(T.filter fun r => (P.sec k).relT n a r.2.1 r.2.2).map Prod.fst])] = M) && smallC M &&
          basesOk N (bs k)) = true) : P.Stored N bs k [a] M := by
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨(P.fullC_one hL hT a).trans h.1.1, h.1.2, h.2⟩

end QED.DimReg.GaussCert

end
