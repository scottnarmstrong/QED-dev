/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Rows.BlockTest
public import QED.FourLoop.GroupV.Rows.ColumnsEq
public import QED.FourLoop.Passage.PathRowChange
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp

/-!
# The change of the functions of a row, from finite tests

The functions of a row are the combinations `H i = ∑ k, S i k * G k` of the functions of the path.
They solve the system of the row if `S' + S A = A' S`. The rows of `S` are tested in blocks
(`Rows/BlockTest`).

* `ChangeBlock.test`: the test of a block; `ChangeData.globalTest`: the tests that belong to no
  block (each row is in a block, the stored rows and columns of `S` have the same entries);
* `ChangeData.sound`: **the identities for all rows**;
* `ChangeData.exceptionalPolynomials`: the leading polynomials of the system and the multipliers `P`
  of the rows. None is zero (`exists_ne_zero_of_mem_exceptionalPolynomials`);
* `ChangeData.isChange`: **the functions of the row solve its system**, outside each finite set that
  contains the zeros of the exceptional polynomials.
-/

open Finset Polynomial
open QED.FourLoop.Passage QED.FourLoop.LoopB.Passage
open QED.FourLoop.Passage.Leg hiding zeroL
open QED.FourLoop.Passage.Packed (scaleL evp_scaleL)
open QED.Quadrature.ComplexPanel (bindN bindN_eq)

@[expose] public section

namespace QED.FourLoop.GroupV.Rows

noncomputable section

/-! ### Blocks -/

/-- A block of rows. The list `multipliers` contains, for each `k` with a polynomial `a k` in some
row, the list of the pairs `(q, a k)`, where `q` is the local number of the row. -/
structure ChangeBlock where
  /-- the sizes for the test `P = w * lead` -/
  B : ℕ
  D : ℕ
  /-- the sizes for each column -/
  sizes : List (ℕ × ℕ)
  rows : BlockRows
  multipliers : List (ℕ × Form)

/-- The test of the columns from `j` on. -/
def changeColumnsTest (G : ℕ → Col) (rs : BlockRows) (af : List (ℕ × Form)) (F : List Col) :
    List (ℕ × ℕ) → List ColumnData → ℕ → Bool :=
  List.rec (fun _ _ _ => true) (fun f _ ih sz cs j => List.rec false
    (fun z sz _ => List.rec false (fun c cs _ =>
    and (changeColumnTest G rs af f z c j) (bindN (Nat.succ j) fun j => ih sz cs j)) cs) sz) F

/-- The test `P = w * lead`, and that `P` is not zero. -/
def rowLeadTest (G : ℕ → Col) (X D E : ℕ) (r : ℕ × ℕ × List ℤ × List ℤ) : Bool :=
  and (not (zeroL r.2.2.2)) (productsTest X D E [((G r.1).e.getD 0 [], [(0, r.2.2.1)]),
    (r.2.2.2, [(0, [-1])])] 0 0 0)

/-- **The test of a block.** -/
def ChangeBlock.test (b : ChangeBlock) (G : ℕ → Col) (F : List Col) (cs : List ColumnData)
    (N n : ℕ) : Bool :=
  and (and (increasingTest N b.rows 0) (and (localNumbersTest b.rows 0)
    (increasingTest n b.multipliers 0))) (and
    (bindN b.D fun D => bindN (Nat.succ (Nat.pow 2 b.B)) fun X => bindN (Nat.pow X D) fun E =>
      b.rows.all (rowLeadTest G X D E))
    (changeColumnsTest G b.rows b.multipliers F b.sizes cs 0))

/-- What is left of the numbers `l` without the rows `L`. -/
def removeRows {α : Type} (L : List (ℕ × α)) : List ℕ → List ℕ :=
  List.rec (fun l => l) (fun p _ ih l => List.rec [] (fun a t ih' =>
    bif Nat.beq a p.1 then ih t else bif Nat.blt a p.1 then a :: ih' else ih (a :: t)) l) L

/-- Each number below `N` is the number of a row of a block. -/
def coverTest (bs : List ChangeBlock) (N : ℕ) : Bool :=
  (bs.foldl (fun l b => removeRows b.rows l) (List.range N)).isEmpty

/-- A number is left or belongs to a row. -/
private theorem mem_removeRows_or {α : Type} {i : ℕ} : ∀ {L : List (ℕ × α)} {l : List ℕ}, i ∈ l →
    i ∈ removeRows L l ∨ ∃ p ∈ L, p.1 = i := by
  intro L
  induction L with
  | nil => exact fun h => .inl h
  | cons p L ih =>
    intro l
    induction l with
    | nil => simp
    | cons a t ih' =>
      intro h
      have h0 : removeRows (p :: L) (a :: t) = bif Nat.beq a p.1 then removeRows L t else
        bif Nat.blt a p.1 then a :: removeRows (p :: L) t else removeRows L (a :: t) := rfl
      rw [h0]
      have lift {l : List ℕ} (h : i ∈ removeRows L l ∨ ∃ p ∈ L, p.1 = i) :
          i ∈ removeRows L l ∨ ∃ q ∈ p :: L, q.1 = i :=
        h.imp_right fun ⟨q, h1, h2⟩ => ⟨q, List.mem_cons_of_mem _ h1, h2⟩
      cases h1 : Nat.beq a p.1
      · cases Nat.blt a p.1
        · exact lift (ih h)
        · rw [Bool.cond_false, Bool.cond_true]
          rcases List.mem_cons.1 h with rfl | h
          · exact .inl List.mem_cons_self
          · exact (ih' h).imp_left (List.mem_cons_of_mem _)
      · rw [Bool.cond_true]
        rcases List.mem_cons.1 h with rfl | h
        · exact .inr ⟨p, List.mem_cons_self, (Nat.eq_of_beq_eq_true h1).symm⟩
        · exact lift (ih h)

/-- Each row belongs to a block. -/
private theorem exists_block_of_coverTest {bs : List ChangeBlock} {N : ℕ}
    (h : coverTest bs N = true) {i : ℕ} (hi : i < N) : ∃ b ∈ bs, ∃ r ∈ b.rows, r.1 = i := by
  have key : ∀ (bs : List ChangeBlock) (l : List ℕ), i ∈ l →
      (bs.foldl (fun l b => removeRows b.rows l) l).isEmpty = true →
      ∃ b ∈ bs, ∃ r ∈ b.rows, r.1 = i := by
    intro bs
    induction bs with
    | nil =>
      intro l h1 h2
      rw [List.foldl_nil, List.isEmpty_iff] at h2
      rw [h2] at h1
      exact absurd h1 (List.not_mem_nil)
    | cons b bs ih =>
      intro l h1 h2
      rcases mem_removeRows_or (L := b.rows) h1 with h3 | h3
      · obtain ⟨b', h4, h5⟩ := ih _ h3 h2
        exact ⟨b', List.mem_cons_of_mem _ h4, h5⟩
      · exact ⟨b, List.mem_cons_self, h3⟩
  exact key bs _ (List.mem_range.2 hi) h

/-- The test of all columns contains the test of each column. -/
private theorem changeColumnsTest_sound {G : ℕ → Col} {rs : BlockRows} {af : List (ℕ × Form)} :
    ∀ {F : List Col} {sz : List (ℕ × ℕ)}
    {cs : List ColumnData} {j : ℕ}, changeColumnsTest G rs af F sz cs j = true → ∀ i < F.length,
      ∃ z, changeColumnTest G rs af (F.getD i default) z (cs.getD i default) (j + i) = true := by
  intro F
  induction F with
  | nil => intro sz cs j _ i hi; simp at hi
  | cons f F ih =>
    intro sz cs j h i hi
    cases sz with
    | nil => exact Bool.noConfusion h
    | cons z sz =>
      cases cs with
      | nil => exact Bool.noConfusion h
      | cons c cs =>
        obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
        rw [bindN_eq] at h2
        cases i with
        | zero => exact ⟨z, h1⟩
        | succ i =>
          have := ih h2 i (by simpa using hi)
          rwa [show j.succ + i = j + (i + 1) by omega] at this

/-! ### The columns of `S` -/

/-- The entries of `l`, from the row `i` on, are found in the columns `g`, all with numbers below
`n`. -/
def entriesTest (g : ℕ → List (ℕ × MatrixEntry)) (n : ℕ) (l : MatrixRows) : ℕ → Bool :=
  List.rec (fun _ => true) (fun r _ ih i => and
    (and (increasingTest n r 0) (List.rec true (fun e _ ih' =>
    and (Option.rec false (fun v => and (Nat.beq v.1 e.2.1) (listTest intTest v.2 e.2.2))
      (findEntry i (g e.1))) ih') r))
      (bindN (Nat.succ i) fun i => ih i)) l

/-- What the test of the entries says for the row `i`. -/
theorem entriesTest_sound {g : ℕ → List (ℕ × MatrixEntry)} {n : ℕ} :
    ∀ {l : MatrixRows} {a : ℕ}, entriesTest g n l a = true → ∀ i,
    increasingTest n (l.getD i []) 0 = true ∧ ∀ e ∈ l.getD i [],
      findEntry (a + i) (g e.1) = some e.2 := by
  intro l
  induction l with
  | nil => intro a _ i; exact ⟨by simp [increasingTest], by simp⟩
  | cons r l ih =>
    intro a h i
    obtain ⟨h0, h2⟩ := (Bool.and_eq_true _ _).mp h
    obtain ⟨h1, h3⟩ := (Bool.and_eq_true _ _).mp h0
    rw [bindN_eq] at h2
    cases i with
    | zero =>
      rw [List.getD_cons_zero]
      refine ⟨h1, ?_⟩
      clear h h0 h1 h2
      induction r with
      | nil => simp
      | cons e r ih' =>
        obtain ⟨h4, h5⟩ := (Bool.and_eq_true _ _).mp h3
        refine List.forall_mem_cons.2 ⟨?_, ih' h5⟩
        rw [add_zero]
        cases h6 : findEntry a (g e.1) with
        | none => rw [h6] at h4; exact Bool.noConfusion h4
        | some v =>
          rw [h6] at h4
          obtain ⟨h7, h8⟩ := (Bool.and_eq_true _ _).mp h4
          exact congrArg some (Prod.ext (Nat.eq_of_beq_eq_true h7)
            (eq_of_listTest eq_of_intTest h8))
    | succ i =>
      rw [List.getD_cons_succ, show a + (i + 1) = a.succ + i by omega]
      exact ih h2 i

/-- The rows and the columns have the same entries. -/
theorem findEntry_comm {l c : MatrixRows} {gl gc : ℕ → List (ℕ × MatrixEntry)} {N n : ℕ}
    (hl : (List.range N).map gl = l) (hc : (List.range n).map gc = c)
    (h1 : entriesTest gc n l 0 = true) (h2 : entriesTest gl N c 0 = true) {i j : ℕ} (hi : i < N)
    (hj : j < n) : findEntry j (l.getD i []) = findEntry i (c.getD j []) := by
  have h3 := (entriesTest_sound h1 i).2
  have h4 := (entriesTest_sound h2 j).2
  rw [zero_add] at h3 h4
  cases h5 : findEntry j (l.getD i []) with
  | some v =>
    have := h3 _ (mem_of_findEntry h5)
    rw [← getD_of_map_range hc [] hj] at this
    exact this.symm
  | none =>
    cases h6 : findEntry i (c.getD j []) with
    | none => rfl
    | some v =>
      have := h4 _ (mem_of_findEntry h6)
      rw [← getD_of_map_range hl [] hi, h5] at this
      exact this

/-- The value of an entry of the matrix. -/
private theorem aeval_storedMatrix_eq {N n : ℕ} {l : MatrixRows} (i : Fin N) (j : Fin n) (x : ℝ)
    (h : Increasing (l.getD i [])) :
    aeval x (storedMatrix N n l i j) = (findEntry j (l.getD i [])).elim 0 (entryValue x) := by
  rw [aeval_storedMatrix]
  exact sum_ite_eq_findEntry (j : ℕ) (entryValue x) h

/-- The value of the derivative of an entry of the matrix. -/
private theorem aeval_derivative_storedMatrix_eq {N n : ℕ} {l : MatrixRows} (i : Fin N) (j : Fin n)
    (x : ℝ) (h : Increasing (l.getD i [])) :
    aeval x (derivative (storedMatrix N n l i j)) = (findEntry j (l.getD i [])).elim 0
      (entryDerivValue x) := by
  rw [aeval_derivative_storedMatrix]
  exact sum_ite_eq_findEntry (j : ℕ) (entryDerivValue x) h

/-! ### All rows -/

/-- The data of the change: the blocks and the columns of `S`. -/
structure ChangeData where
  blocks : List ChangeBlock
  columns : List ColumnData

/-- The test of a system: the numbers of the rows increase, no leading polynomial is zero. -/
def leadsTest (F : List Col) : Bool := and (incrs F) (F.all fun c => not (zeroL (c.e.getD 0 [])))

/-- The tests that do not belong to a block; `gl` and `gc` give the rows and the columns of `S`. -/
def ChangeData.globalTest (T : ChangeData) (S F : List Col) (l c : MatrixRows)
    (gl gc : ℕ → List (ℕ × MatrixEntry)) (N n : ℕ) : Bool :=
  and (and (and (Nat.beq S.length N) (Nat.beq F.length n)) (and (incrs S) (leadsTest F)))
    (and (and (entriesTest gc n l 0) (entriesTest gl N c 0)) (and (coverTest T.blocks N)
      (T.columns.all fun c => and (Nat.blt 0 c.1) (denominatorsTest c.1 c.2))))

/-- The polynomials by which the proof divides: the leading polynomials of the system along the
path, and the multipliers `P` of the rows. -/
def ChangeData.exceptionalPolynomials (T : ChangeData) (F : List Col) : List (List ℤ) :=
  F.map (fun c => c.e.getD 0 []) ++ T.blocks.flatMap fun b => b.rows.map fun r => r.2.2.2

/-- **The identities of a row**, with values at `x`. -/
structure ChangeRowEq {N n : ℕ} (S F : List Col) (l : MatrixRows) (i : Fin N) (w P : List ℤ)
  (a : ℕ → ℝ) (x : ℝ) : Prop where
  lead : evp P x = evp w x * evp (eqLead S i) x
  fst : ∀ k : Fin n, a k * evp (eqLead F k) x = evp P x * aeval x (storedMatrix N n l i k)
  snd : ∀ j : Fin n, ∑ k : Fin n, a k * evp (eqCoef F k j) x + evp P x *
    aeval x (derivative (storedMatrix N n l i j)) =
    evp w x * ∑ k : Fin N, evp (eqCoef S i k) x * aeval x (storedMatrix N n l k j)

/-- None of the exceptional polynomials is zero. -/
theorem ChangeData.exists_ne_zero_of_mem_exceptionalPolynomials {T : ChangeData} {S F : List Col}
    {l c : MatrixRows} {gl gc : ℕ → List (ℕ × MatrixEntry)} {N n : ℕ} {G : ℕ → Col}
    (h : T.globalTest S F l c gl gc N n = true)
    (hb : ∀ b ∈ T.blocks, b.test G F T.columns N n = true) :
    ∀ p ∈ T.exceptionalPolynomials F, ∃ c ∈ p, c ≠ 0 := by
  simp only [globalTest, leadsTest, Bool.and_eq_true] at h
  intro p hp
  rcases List.mem_append.1 hp with h1 | h1
  · obtain ⟨c, h2, rfl⟩ := List.mem_map.1 h1
    exact exists_ne_zero_of_zeroL (by simpa using List.all_eq_true.1 h.1.2.2.2 c h2)
  · obtain ⟨b, h2, h3⟩ := List.mem_flatMap.1 h1
    obtain ⟨r, h4, rfl⟩ := List.mem_map.1 h3
    have h5 := hb b h2
    simp only [ChangeBlock.test, bindN_eq, Bool.and_eq_true] at h5
    have h6 := List.all_eq_true.1 h5.2.1 r h4
    simp only [rowLeadTest, Bool.and_eq_true] at h6
    exact exists_ne_zero_of_zeroL (by simpa using h6.1)

/-- **The tests prove the identities of all rows.** -/
theorem ChangeData.sound {T : ChangeData} {S F : List Col} {l c : MatrixRows}
    {gl gc : ℕ → List (ℕ × MatrixEntry)} {G : ℕ → Col} {N n : ℕ} (hG : (List.range N).map G = S)
    (hl : (List.range N).map gl = l) (hc : (List.range n).map gc = c)
    (hcs : T.columns.map (fun c => c.2) = c) (h : T.globalTest S F l c gl gc N n = true)
    (hb : ∀ b ∈ T.blocks, b.test G F T.columns N n = true) (i : Fin N) :
    ∃ w P : List ℤ, P ∈ T.exceptionalPolynomials F ∧ ∃ a :
      ℕ → ℝ → ℝ, ∀ x, ChangeRowEq (n := n) S F l i w P (fun k => a k x) x := by
  simp only [globalTest, leadsTest, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3, h4, h5⟩, ⟨h6, h7⟩, h8, h9⟩ := h
  have h1 : S.length = N := Nat.eq_of_beq_eq_true h1
  have h2 : F.length = n := Nat.eq_of_beq_eq_true h2
  obtain ⟨b, hb1, r, hr, hri⟩ := exists_block_of_coverTest h8 i.2
  have hb2 := hb b hb1
  simp only [ChangeBlock.test, bindN_eq, Bool.and_eq_true] at hb2
  obtain ⟨⟨h10, h11, h12⟩, h13, h14⟩ := hb2
  have h15 := List.all_eq_true.1 h13 r hr
  simp only [rowLeadTest, Bool.and_eq_true] at h15
  obtain ⟨q, hq, hrq⟩ := List.mem_iff_getElem.1 hr
  have hl' (i : ℕ) : Increasing (l.getD i []) := (increasing_of_test (entriesTest_sound h6 i).1).1
  have hc' (j : ℕ) : Increasing (c.getD j []) ∧ ∀ p ∈ c.getD j [], p.1 < N :=
    ⟨(increasing_of_test (entriesTest_sound h7 j).1).1, fun p hp =>
      ((increasing_of_test (entriesTest_sound h7 j).1).2 p hp).2⟩
  have hGi {k : ℕ} (hk : k < N) : S.getD k default = G k := getD_of_map_range hG default hk
  have hcol (j : Fin n) (x : ℝ) := by
    have hj : (j : ℕ) < T.columns.length := by
      have h16 : c.length = n := by rw [← hc]; simp
      have h17 : T.columns.length = n := by rw [← h16, ← hcs, List.length_map]
      rw [h17]; exact j.2
    have h17 : (T.columns.getD j default).2 = c.getD j [] := by
      rw [← hcs, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by simpa using hj),
        List.getElem_map]
    have h18 := (Bool.and_eq_true _ _).mp (List.all_eq_true.1 h9 (T.columns.getD j default)
      (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj))
    have h19 : (F.getD j default) ∈ F := by
      rw [List.getD_eq_getElem _ _ (h2 ▸ j.2)]; exact List.getElem_mem _
    have h0 := (changeColumnsTest_sound h14 j (h2 ▸ j.2)).choose_spec
    have h20 := changeColumnTest_sound h0 (increasing_of_test h10).1 h11 (increasing_of_test h12).1
      (by rw [h17]; exact (hc' j).1) (increasing_of_incr (incrs_sound h4 _ h19)) (fun e he => by
        rw [h17] at he
        have h21 := (hc' j).2 e he
        rw [← hGi h21]
        refine increasing_of_incr (incrs_sound h3 _ ?_)
        rw [List.getD_eq_getElem _ _ (h1 ▸ h21)]; exact List.getElem_mem _)
      (Nat.blt_eq.mp h18.1).ne' h18.2 hq x
    rw [zero_add, h17, hrq, hri, ← findEntry_comm hl hc h6 h7 i.2 j.2] at h20
    exact h20
  refine ⟨r.2.2.1, r.2.2.2, List.mem_append_right _
    (List.mem_flatMap.2 ⟨b, hb1, List.mem_map.2 ⟨r, hr, rfl⟩⟩),
    fun k x => formPart q x (formAt b.multipliers k), fun x => ⟨?_, fun k => ?_, fun j => ?_⟩⟩
  · have h16 := products_eq_zero_of_test le_rfl h15.2 x (unitAt 0)
    simp only [Cmb.sum, Form.sum, unitAt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      ite_true, mul_one, add_zero] at h16
    have h17 : evp [-1] x = -1 := by simp [evp]
    rw [h17, hri, ← hGi i.2] at h16
    change _ = _ * evp ((S.getD i default).e.getD 0 []) x
    linear_combination -h16
  · rw [aeval_storedMatrix_eq i k x (hl' i), mul_comm, ← (hcol k x).1]
    rfl
  · have h16 := (hcol j x).2
    rw [aeval_derivative_storedMatrix_eq i j x (hl' i)]
    have h17 := sum_formAt (q := q) (x := x) (N :=
        n) (fun k => evp (entL k (F.getD j default).ent) x) h12
    have h18 : ∑ k : Fin N, evp (eqCoef S i k) x * aeval x (storedMatrix N n l k j) =
        ((c.getD j []).map fun e => evp (entL i (G e.1).ent) x * entryValue x e.2).sum := by
      rw [← sum_findEntry (fun k g => evp (entL i (G k).ent) x * entryValue x g) (hc' j).1
        (hc' j).2]
      refine sum_congr rfl fun k _ => ?_
      rw [aeval_storedMatrix_eq k j x (hl' k), findEntry_comm hl hc h6 h7 k.2 j.2, ← hGi k.2]
      cases findEntry (k : ℕ) (c.getD j []) with
      | none => exact mul_zero _
      | some g => rfl
    rw [h18, ← h16, ← h17]
    rfl

/-- **The change of the functions of a row.** -/
theorem ChangeData.isChange {n : ℕ} {r : RowFunctions (n := n)} {T : ChangeData} {S F : List Col}
    {l c : MatrixRows} {gl gc : ℕ → List (ℕ × MatrixEntry)} {G : ℕ → Col} {bad : Finset ℝ}
    (hD : r.D.sys = S) (hS : r.S = storedMatrix r.N n l) (hG : (List.range r.N).map G = S)
    (hl : (List.range r.N).map gl = l) (hc : (List.range n).map gc = c)
    (hcs : T.columns.map (fun c => c.2) = c) (h : T.globalTest S F l c gl gc r.N n = true)
    (hb : ∀ b ∈ T.blocks, b.test G F T.columns r.N n = true)
    (hbad : ∀ p ∈ T.exceptionalPolynomials F, ∀ x : ℝ, x ∉ bad → evp p x ≠ 0) :
    r.IsChange (fun k x => evp (eqLead F k) x) (fun k j x => evp (eqCoef F k j) x) bad := by
  classical
  subst hD
  choose w P hP a ha using fun i => T.sound hG hl hc hcs h hb i
  have hF (k : Fin n) (x : ℝ) (hx : x ∉ bad) : evp (eqLead F k) x ≠ 0 := by
    refine hbad _ (List.mem_append_left _ (List.mem_map.2 ⟨F.getD k default, ?_, rfl⟩)) x hx
    simp only [globalTest, Bool.and_eq_true] at h
    have h1 : F.length = n := Nat.eq_of_beq_eq_true h.1.1.2
    rw [List.getD_eq_getElem _ _ (h1 ▸ k.2)]
    exact List.getElem_mem _
  have hP' (i : Fin r.N) (x : ℝ) (hx : x ∉ bad) : evp (P i) x ≠ 0 := hbad _ (hP i) x hx
  refine isChange_of_identity (fun i x => if x ∈ bad then 0 else evp (P i) x)
    (fun i k x => if x ∈ bad then 0 else evp (P i) x / evp (eqLead F k) x) (fun i k x _ => ?_)
      (fun i x _ hx => ?_)
    (fun i x _ hx => ?_) (fun i j x => ?_)
  · by_cases hx : x ∈ bad
    · simp [hx]
    · simp only [ite_eq_right hx]
      rw [mul_div_cancel₀ _ (hF k x hx)]
  · intro h1
    exact hP' i x hx (by rw [(ha i x).lead, h1, mul_zero])
  · rw [ite_eq_right hx]
    exact hP' i x hx
  · by_cases hx : x ∈ bad
    · simp [hx]
    · simp only [ite_eq_right hx]
      have h1 (k : Fin n) : aeval x (r.S i k) *
          (evp (eqCoef F k j) x * (evp (P i) x / evp (eqLead F k) x)) =
          a i k x * evp (eqCoef F k j) x := by
        have h2 := (ha i x).fst k
        rw [← hS] at h2
        have h3 := hF k x hx
        field_simp
        linear_combination -evp (eqCoef F k j) x * h2
      have h4 := (ha i x).snd j
      rw [← hS] at h4
      rw [sum_congr rfl fun k _ => h1 k, (ha i x).lead]
      rw [(ha i x).lead] at h4
      linear_combination evp (eqLead r.D.sys i) x * h4

end

end QED.FourLoop.GroupV.Rows
