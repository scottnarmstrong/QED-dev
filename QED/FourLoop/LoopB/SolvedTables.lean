/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.SolvedKeys
public import QED.FourLoop.LoopB.SolvedDerived

/-!
# The solution of relations from several tables

The relations of a solution may come from several tables of certificates, each with its own
numbers for the columns. So the relation `i` has its own function `γ i`, which gives the numbers
of its columns in the solution. The tests are those of `SolvedKeys.lean`,
where the relations of one group may belong to different tables.

* `GroupData.sysOf`: the solution of these relations; for one table it is `GroupData.sys`;
* `GroupData.sysOf_ok`: **the tests of the groups and of the matrix prove all conditions of
  `Solution.Ok`**;
* `GroupData.tables_vanish`: **an equation tends to zero**, if it passes the test
  `GroupData.derOkK` with its relation, and all relations of the tables tend to zero;
* `GroupData.equations_vanish`: the same for a list of equations, in the columns of a common list;
* `GroupData.viaOk`, `GroupData.viaOk_back`: the test that the columns of a certificate of one
  table are those of the common list. With this, `GroupData.relVanishes_via` and its variants show
  that the relation tends to zero;
* `GroupData.relVanishes_cmb`: a relation tends to zero if it is a combination of forms which do.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Passage

open QED.Algebra.SparseUnit
open QED.FourLoop.LoopB.NumberB
open QED.FourLoop.Passage QED.FourLoop.Passage.Packed QED.FourLoop.Passage.Leg

noncomputable section

namespace GroupData

/-- The solution with the relations of the table `rel`, where the relation `i` has the numbers
`γ i` of its columns. -/
def sysOf (S : GroupData) (γ : ℕ → ℕ → ℕ) (rel : ℕ → PackedRel) : Solution :=
  S.solution (fun i => (rel i).form (γ i)) 1 (oneBlock S.m)

variable {S : GroupData} {γ : ℕ → ℕ → ℕ} {rel : ℕ → PackedRel}

/-- The solution for one table. -/
theorem sysOf_const (S : GroupData) (γ : ℕ → ℕ) (rel : ℕ → PackedRel) :
    S.sysOf (fun _ => γ) rel = S.sys γ rel := rfl

theorem sysOf_pos_of_le {c : ℕ} (h : S.N ≤ c) : (S.sysOf γ rel).pos c = c - S.N :=
  sys_pos_of_le (γ := γ 0) (rel := rel) h

theorem sysOf_pos_of_lt {c : ℕ} (h : c < S.N) : (S.sysOf γ rel).pos c = S.m :=
  sys_pos_of_lt (γ := γ 0) (rel := rel) h

/-- **All conditions of the solution**, from the tests of the expressions, of the groups and of the
matrix. -/
theorem sysOf_ok (hs : sumFits S.B S.h S.k = true) (h : ∀ j < S.m, S.entryOk j = true)
    (hr : ∀ i < S.m, (S.sysOf γ rel).Solves ((rel i).form (γ i))) {r : ℕ → List (ℕ × ℕ)}
    {x : ℕ} (hp : ∀ i < S.m, ∃ c n, S.rowOkK x 31 c n (γ i) i (rel i) (r i) = true)
    (hz : ∀ y : ℕ → ZMod 31, (∀ i < S.m, rowSum y (r i) = 0) → ∀ c < S.m, y c = 0) :
    (S.sysOf γ rel).Ok where
  pos_o j _ := by
    change (S.sysOf γ rel).pos (S.N + j) = j
    rw [sysOf_pos_of_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  o_pos c hc := by
    by_cases h1 : S.N ≤ c
    · rw [sysOf_pos_of_le h1]
      exact Nat.add_sub_cancel' h1
    · rw [sysOf_pos_of_lt (not_le.1 h1)] at hc
      exact absurd hc (lt_irrefl _)
  den j hj := den_ne hs (h j hj)
  num j hj u hu := by
    have h1 := h j hj
    simp only [entryOk, Bool.and_eq_true] at h1
    rw [sysOf_pos_of_lt (SExp.lt_of_ok h1.2.2.1 u hu)]
    exact le_rfl
  first := rfl
  last := rfl
  le s _ := by
    change oneBlock S.m (s + 1) ≤ S.m
    exact le_rfl
  below s _ i _ _ u _ hu := hu
  inv s hs := by
    obtain rfl : s = 0 := Nat.lt_one_iff.1 hs
    exact Solution.inv_of_rows (S := S.sysOf γ rel) (x₀ := x) rfl rfl
      (fun i hi y => (hp i hi).elim fun _ h => h.elim fun _ h =>
        rowOkK_sound (by norm_num) h _ 1 (oneBlock S.m) y) hz
  solves := hr

/-- **The relations of a group are solved** by the expressions. -/
theorem range_solvesK {G : Group} {δ : ℕ → ℕ} (hs : sumFits S.B S.h S.k = true)
    (h : ∀ j < S.m, S.entryOk j = true) (hl : S.lamOk G = true) {a k c : ℕ}
    (ht : rangeAll (fun i => S.relOkK G δ c i (rel i)) a k = true) :
    Range (fun i => (S.sysOf γ rel).Solves ((rel i).form δ)) a (a + k) := by
  intro i h1 h2
  obtain ⟨h0, h3⟩ := (Bool.and_eq_true _ _).mp (rangeAll_spec ht i h1 h2)
  split_ifs at h3 with h4
  rw [← PackedRel.form_keyed h0]
  exact solves hs h hl h3 _ _ _

variable {bad : Finset ℝ} {W : ℝ → ℝ → ℕ → ℝ}

/-- **The general theorem.** The expressions `S` pass their test, they solve the relations of the
tables, and the matrix of the relations is invertible. If all relations tend to zero for the
values `W` of the columns, then so does each equation `q` that follows from a relation `r` by the
test `derOkK`. The set `bad` contains the zeros of the denominators, of the determinant and of the
factor of the equation. -/
theorem tables_vanish (hS : (S.sysOf γ rel).Ok) (hs : sumFits S.B S.h S.k = true)
    (h : ∀ j < S.m, S.entryOk j = true) (hb : (S.sysOf γ rel).zeros ⊆ bad)
    (hf : ∀ i < S.m, ((rel i).form (γ i)).Vanishes bad W) {G : Group} (hl : S.lamOk G = true)
    {δ : ℕ → ℕ} {c i : ℕ} {r : PackedRel} {q : Der} (ht : S.derOkK G δ c i r q = true)
    (hz : (listPoly q.g).roots.toFinset ⊆ bad) (h0 : (r.form δ).Vanishes bad W) :
    q.form.Vanishes bad W := by
  simp only [derOkK, Bool.and_eq_true, Bool.not_eq_true'] at ht
  obtain ⟨h5, ⟨h1, h2⟩, h3⟩ := ht
  rw [← PackedRel.form_keyed h5] at h0
  split_ifs at h3 with h4
  refine hS.row_vanishes hb hf (reduces hs h hl h3 _ _ _) h1 hz h0 fun u hu => ?_
  rw [sysOf_pos_of_lt (Nat.blt_eq.mp (List.all_eq_true.1 h2 u hu))]
  exact le_rfl

/-! ### The relations of the tables -/

variable {K N K' N' : ℕ} {s δ back : ℕ → ℕ}

/-- The test of the columns of a certificate from a table with the function `s` into the common
list: the common list has each of them, and it is the column `back c` for the number `c` in the
solution. -/
def viaOk (K N K' N' : ℕ) (s δ back : ℕ → ℕ) (v : List (ℕ × ℕ)) : Bool :=
  v.all fun b => and (columnIn K N K' N' s b.1)
    (Nat.beq (back (δ b.1)) (Passage.grow K K' s b.1))

/-- **The columns of a certificate have the same values** in its table and in the common list. -/
theorem viaOk_back {A : Fin K → QED.Algebra.RowCert.Side}
    {A' : Fin K' → QED.Algebra.RowCert.Side} (hs : Portion A N A' N' s) {v : List (ℕ × ℕ)}
    (h : viaOk K N K' N' s δ back v = true) (d x : ℝ) :
    ∀ b ∈ v, extVal A' N' d x (back (δ b.1)) = extVal A N d x b.1 := by
  intro b hb
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.1 h b hb)
  rw [Nat.eq_of_beq_eq_true h2, hs.value_eq h1]

variable {A : Fin K → QED.Algebra.RowCert.Side} {A' : Fin K' → QED.Algebra.RowCert.Side}
  {t : SysTab}

/-- A table with the functions of the common list, in their order. -/
theorem portion_self (A : Fin K → QED.Algebra.RowCert.Side) (h : N ≤ K) :
    Portion A N A N fun i => i := ⟨h, h, fun _ _ => rfl⟩

/-- The relation of a certificate from a table, in the columns of the common list. -/
theorem relVanishes_via (hs : Portion A N A' N' s) {c : SysCert}
    (h : (c.full K N t).Vanishes bad (extVal A N)) (hb : Nat.beq c.b (K + N) = true)
    {r : PackedRel} (hr : r = ⟨t.P.free, 0, c.v⟩) (hd : viaOk K N K' N' s δ back c.v = true) :
    (r.form δ).Vanishes bad fun d x c => extVal A' N' d x (back c) :=
  relVanishes_of h hb hr fun d x b hb => viaOk_back hs hd d x b hb

/-- The relation of a certificate for a derivative, which has the first column. -/
theorem relVanishes_via_own (hs : Portion A N A' N' s) {c : SysCert}
    (h : (c.full K N t).Vanishes bad (extVal A N)) (hb : Nat.beq c.b (K + N) = false)
    {r : PackedRel} (hr : r = ⟨t.P.free, 0, (c.b, c.r.g₀) :: c.v⟩)
    (hd : viaOk K N K' N' s δ back ((c.b, c.r.g₀) :: c.v) = true) :
    (r.form δ).Vanishes bad fun d x c => extVal A' N' d x (back c) :=
  relVanishes_own h hb hr fun d x b hb => viaOk_back hs hd d x b hb

/-- The relation of a certificate of higher order. -/
theorem relVanishes_via_ord (hs : Portion A N A' N' s) {q : OrdCert}
    (h : (q.form K N t).Vanishes bad (extVal A N)) (hb : Nat.beq q.c.b (K + N) = true)
    {r : PackedRel} (hr : r = ⟨t.mulBox q.n, q.k, q.c.v⟩)
    (hd : viaOk K N K' N' s δ back q.c.v = true) :
    (r.form δ).Vanishes bad fun d x c => extVal A' N' d x (back c) :=
  relVanishes_ord_of h hb hr fun d x b hb => viaOk_back hs hd d x b hb

/-- A statement about the relations of one table, for the function `γ` of all relations. -/
theorem range_sel {p : (ℕ → ℕ) → ℕ → Prop} {a b : ℕ} (hγ : ∀ i, a ≤ i → i < b → γ i = δ)
    (h : Range (p δ) a b) : Range (fun i => p (γ i) i) a b := by
  intro i h1 h2
  rw [hγ i h1 h2]
  exact h i h1 h2

/-- **A relation that is a combination of forms that tend to zero** tends to zero, too. -/
theorem relVanishes_cmb {V : ℝ → ℝ → ℕ → ℝ} {r : PackedRel} {B D M : ℕ} {l : List ℕ} {c : Cmb}
    (h : cmbOkAt B D M l (([-1], Form.cols back (r.form δ)) :: c) = true)
    (hc : ∀ q ∈ c, Form.Vanishes bad V q.2) :
    (r.form δ).Vanishes bad fun d x c => V d x (back c) := by
  refine (Form.Vanishes.of_cmb h hc).congr fun _ _ _ => Filter.Eventually.of_forall fun p => ?_
  change _ = _
  rw [Form.cols_sum]

/-! ### The equations in the columns of the common list -/

/-- The first `n` equations with the numbers `fn i` of their functions, in the columns of the
common list. -/
def equations (q : ℕ → Der) (fn back : ℕ → ℕ) (n : ℕ) : List (ℕ × Form) :=
  (List.range n).map fun i => (fn i, (q i).form.map fun u => (back u.1, u.2))

/-- The zeros of the denominators, of the determinant, and of the factors of `n` equations. -/
def tablesBad (S : GroupData) (γ : ℕ → ℕ → ℕ) (rel : ℕ → PackedRel) (q : ℕ → Der) (n : ℕ) :
    Finset ℝ := by
  classical
  exact (S.sysOf γ rel).zeros ∪
    (Finset.range n).biUnion fun i => (listPoly (q i).g).roots.toFinset

/-- **The equations tend to zero.** The expressions pass their test and solve the relations, the
matrix is invertible, and each equation passes the test with its relation in some group. The
relations of the tables and those of the equations tend to zero for the values `V` of the common
list. -/
theorem equations_vanish {V : ℝ → ℝ → ℕ → ℝ} (hS : (S.sysOf γ rel).Ok)
    (hs : sumFits S.B S.h S.k = true) (h : ∀ j < S.m, S.entryOk j = true)
    (hf : ∀ i < S.m, ((rel i).form (γ i)).Vanishes bad fun d x c => V d x (back c))
    {q : ℕ → Der} {r : ℕ → PackedRel} {ε : ℕ → ℕ → ℕ} {n : ℕ} (fn : ℕ → ℕ)
    (ht : ∀ i < n, ∃ G c, S.lamOk G = true ∧ S.derOkK G (ε i) c i (r i) (q i) = true)
    (h0 : ∀ i < n, ((r i).form (ε i)).Vanishes bad fun d x c => V d x (back c))
    (hb : S.tablesBad γ rel q n ⊆ bad) : RowsVanish bad V (equations q fn back n) := by
  classical
  have key : ∀ i < n, Form.Vanishes bad V ((q i).form.map fun u => (back u.1, u.2)) := by
    intro i hi
    obtain ⟨G, c, h1, h2⟩ := ht i hi
    refine (tables_vanish hS hs h (Finset.union_subset_left hb) hf h1 h2 (fun x hx =>
      Finset.union_subset_right hb (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi, hx⟩))
        (h0 i hi)).congr fun _ _ _ => Filter.Eventually.of_forall fun p => ?_
    simp only [Form.sum, List.map_map]
    rfl
  have h3 : ∀ l : List ℕ, (∀ i ∈ l, i < n) →
      RowsVanish bad V (l.map fun i => (fn i, (q i).form.map fun u => (back u.1, u.2))) := by
    intro l
    induction l with
    | nil => exact fun _ => trivial
    | cons i l ih =>
      exact fun hl => ⟨key i (hl i List.mem_cons_self),
        ih fun j hj => hl j (List.mem_cons_of_mem _ hj)⟩
  exact h3 _ fun i hi => List.mem_range.1 hi

end GroupData

end

end QED.FourLoop.LoopB.Passage
