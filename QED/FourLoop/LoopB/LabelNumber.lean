/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.LabelPieces
public import QED.FourLoop.LoopB.LabelRelations
public import QED.FourLoop.LoopB.NumberJoin

/-!
# A certificate in pieces from its check by labels

The field `reduces` of `NumberB.Pieces.Good` for a certificate whose rows, terms and labels are in
tables. `LabelTests` has all tests as its fields. They are theorems of single files, so that each
file evaluates only its own part of the data:

* the parts of the table of rows, joined by `RowsPart.nd`;
* the end of the table of terms, the list of the templates, and the comparison of each block;
* the pieces of the labels, joined by their cuts;
* one comparison for the whole certificate, `cutsOk`.

`LabelTests.reduces_one` and `LabelTests.reduces_free` give the reduction for the relations at the
mass one and for every mass.

The certificate has `m` pieces of the combination, each with one block for its part of the
combination and one block for each function. The block of a function is empty if the function
belongs to another piece. The pieces of the labels do not depend on this cut.
-/

@[expose] public section

noncomputable section

open Finset
open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel
open QED.DimReg.GaussCert (MTab Chg)
open QED.FourLoop.LoopB.Families (sys zeroLab PTab Src MovesGood infs srcsOk blockSrcOk
  reduces_of_sources partsOneTwo partsFreeTwo partsOneTwo_of partsFreeTwo_of movesGood_one
  movesGood_free tabOneTwo tabFreeTwo prob)

namespace QED.FourLoop.LoopB.NumberB

variable {N : ℕ}

/-! ### The list of all blocks -/

theorem length_flatMap {α : Type*} {f : ℕ → List α} {c : ℕ} (hf : ∀ i, (f i).length = c) (m : ℕ) :
    ((List.range m).flatMap f).length = m * c := by
  induction m with
  | zero => rw [zero_mul]; rfl
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih, hf,
      Nat.succ_mul]

/-- The entry `r` of the list `i`. -/
theorem getD_flatMap {α : Type*} {f : ℕ → List α} {c : ℕ} (hf : ∀ i, (f i).length = c) (x : α)
    {i r : ℕ} (hr : r < c) : ∀ {m : ℕ}, i < m →
      ((List.range m).flatMap f).getD (i * c + r) x = (f i).getD r x := by
  intro m
  induction m with
  | zero => exact fun h => absurd h (Nat.not_lt_zero _)
  | succ m ih =>
    intro hi
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hl := length_flatMap hf m
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | rfl
    · rw [List.getD_append _ _ _ _ ?_, ih h1]
      rw [hl]
      calc i * c + r < i * c + c := Nat.add_lt_add_left hr _
        _ = (i + 1) * c := (Nat.succ_mul i c).symm
        _ ≤ m * c := Nat.mul_le_mul_right c h1
    · rw [List.getD_append_right _ _ _ _ (by rw [hl]; exact Nat.le_add_right _ _), hl,
        Nat.add_sub_cancel_left]

/-- The combination in the block `k` of a certificate. -/
def Pieces.side (C : Pieces N) (S : Fin N → Side) (k : ℕ) : Side :=
  (((List.range C.m).flatMap (C.cert S).blocks).getD k (0, [])).2

theorem Pieces.length_blocks (C : Pieces N) (S : Fin N → Side) (i : ℕ) :
    ((C.cert S).blocks i).length = C.l + 1 := by
  rw [Passage.Cert.blocks, blocksOf, List.length_cons, List.length_ofFn]
  rfl

/-- The first block of the piece `i` has the part of the combination. -/
theorem Pieces.side_zero (C : Pieces N) (S : Fin N → Side) {i : ℕ} (hi : i < C.m) :
    C.side S (i * (C.l + 1)) = C.bp i := by
  have h := getD_flatMap (C.length_blocks S) (0, []) (Nat.succ_pos C.l) hi
  rw [Pieces.side, ← Nat.add_zero (i * (C.l + 1)), h]
  rfl

/-- The other blocks of the piece `i` are those of the functions. -/
theorem Pieces.side_succ (C : Pieces N) (S : Fin N → Side) {i : ℕ} (hi : i < C.m) (j : Fin C.l) :
    C.side S (i * (C.l + 1) + (j + 1)) = if i = C.home j then S (C.σ j) else [] := by
  have h := getD_flatMap (C.length_blocks S) (0, []) (Nat.succ_lt_succ j.2) hi
  rw [Pieces.side, h, Passage.Cert.blocks, blocksOf, List.getD_cons_succ,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  have hj : (j : ℕ) < (C.cert S).l := j.2
  rw [dite_eq_left hj]
  rfl

/-- **All blocks are compared** if the parts of the combination and the functions are. -/
theorem Pieces.sides (C : Pieces N) (S : Fin N → Side) {Q : ℕ → Side → Prop}
    (h : ∀ i < C.m, Q (i * (C.l + 1)) (C.bp i))
    (h' : ∀ i < C.m, ∀ j : Fin C.l,
      Q (i * (C.l + 1) + (j + 1)) (if i = C.home j then S (C.σ j) else [])) :
    ∀ k < C.m * (C.l + 1), Q k (C.side S k) := by
  intro k hk
  have h1 : k / (C.l + 1) < C.m := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hk)
  have h2 : k % (C.l + 1) < C.l + 1 := Nat.mod_lt _ (Nat.succ_pos _)
  have h3 : k / (C.l + 1) * (C.l + 1) + k % (C.l + 1) = k := Nat.div_add_mod' _ _
  rw [← h3]
  generalize k % (C.l + 1) = r at *
  cases r with
  | zero => rw [Nat.add_zero, C.side_zero S h1]; exact h _ h1
  | succ r =>
    have h4 := C.side_succ S h1 ⟨r, Nat.lt_of_succ_lt_succ h2⟩
    dsimp only at h4
    rw [h4]
    exact h' _ h1 ⟨r, _⟩

/-! ### The reduction -/

/-- **The tests of a check by labels** for a certificate in pieces. Each field is a theorem of one
or several files. There are `n` rows for relations and one for each block, `rows` in all, and the
certificate uses the relations of `p` and the moves of `t`. The condition `fr` is true if the
relations are those for every mass. -/
structure LabelTests (C : Pieces N) (S : Fin N → Side) (p : PTab) (t : MTab) (fr : Bool)
    -- the tables of rows, of terms and of templates, each with the block of its missing entries
    (R : BT ByLabel.Row) (dR : B32 (B8 ByLabel.Row)) (T : BT Term) (dT : B32 (B8 Term))
    (L : BT Src) (dL : B32 (B8 Src))
    -- the depths, the numbers of the entries, and the sum of the weights of all rows
    (d dS n rows nT nR nO Wt : ℕ)
    -- the cuts of the labels
    (A : ℕ) (cuts : List (ℕ × ℕ)) : Prop where
  /-- The missing entries of the table of terms are no terms. -/
  noTerm : ∀ i, blockAt i dT = .none
  /-- The table of rows, joined from its parts by `RowsPart.nd`. -/
  rowPart : RowsPart C.P.cfg (infs p t n 0 nO fun o => L.at dL (2 ^ dS / 2) o) rows dR R d 0 0 Wt
  /-- The table of rows has room for all rows. -/
  rowSize : Nat.ble rows (Nat.mul (nat_lit 256) (Nat.pow (nat_lit 2) d)) = true
  /-- The number of the rows. -/
  count : Nat.beq rows (Nat.add n (Nat.mul C.m (Nat.succ C.l))) = true
  /-- The rows of the blocks. -/
  blocks : blocksOk C.P.cfg (fun j => R.at dR (2 ^ d / 2) j)
    ((List.range C.m).flatMap (C.cert S).blocks) n nR = true
  /-- The end of the table of terms. -/
  terms : termsOk T nT = true
  /-- The list of the templates. -/
  srcs : srcsOk fr p t (fun x => T.at dT 2048 x) nT nR (Nat.mul C.m (Nat.succ C.l)) L dS nO = true
  /-- The first block of each piece is its part of the combination. -/
  first : ∀ i < C.m, blockSrcOk C.P (fun x => T.at dT 2048 x)
    (fun o => L.at dL (2 ^ dS / 2) o) nR (i * (C.l + 1)) (C.bp i) = true
  /-- The other blocks of each piece are the functions which belong to it. -/
  funs : ∀ i < C.m, ∀ j : Fin C.l, blockSrcOk C.P (fun x => T.at dT 2048 x)
    (fun o => L.at dL (2 ^ dS / 2) o) nR (i * (C.l + 1) + (j + 1))
      (if i = C.home j then S (C.σ j) else []) = true
  /-- The pieces of the labels, one for each cut. -/
  labels : LabelPieces (act C.P.cfg R dR (2 ^ d / 2) T dT) C.P.cfg.isZ (zeroR zeroLab)
    ((rows + 1) * 2 ^ 20) A cuts
  /-- The comparison for the whole certificate. -/
  cut : cutsOk C.P A cuts Wt = true

section

variable {C : Pieces N} {S : Fin N → Side} {p : PTab} {t : MTab} {fr : Bool}
  {R : BT ByLabel.Row} {dR : B32 (B8 ByLabel.Row)} {T : BT Term} {dT : B32 (B8 Term)}
  {L : BT Src} {dL : B32 (B8 Src)} {d dS n rows nT nR nO Wt A : ℕ} {cuts : List (ℕ × ℕ)}

theorem LabelTests.box
    (h : LabelTests C S p t fr R dR T dT L dL d dS n rows nT nR nO Wt A cuts) : C.P.ok = true :=
  (h.labels.exists_run h.cut).1

/-- **The check by labels proves the reduction of a certificate in pieces**, for a table of
relations with the parts `p` and the moves `t`. -/
theorem LabelTests.reduces
    (h : LabelTests C S p t fr R dR T dT L dL d dS n rows nT nR nO Wt A cuts)
    {T₀ : QED.Algebra.RowCert.Tab} (tab : C.tab = .nd T₀ (t.tab 56))
    (free : fr = true → C.P.D + 1 ≤ C.P.S) (parts : p.Of T₀)
    (moves : MovesGood C.P (sys (.nd T₀ (t.tab 56))) t) :
    Reduces C.P (sys C.tab) (C.cert S).blocks C.m := by
  obtain ⟨box, K, b, W, ls, run, start, stop, total⟩ := h.labels.exists_run h.cut
  obtain ⟨r1, r2⟩ := rows_of_part h.rowPart h.rowSize
  have hl := length_flatMap (C.length_blocks S) C.m
  rw [tab]
  refine reduces_of_sources (s := C.side S) (i₀ := 0) box free parts moves h.noTerm
    ((Nat.eq_of_beq_eq_true h.count).trans (congrArg (n + ·) hl.symm)) r1 r2 h.blocks h.terms
    h.srcs (C.sides S (Q := fun k s => blockSrcOk C.P (fun x => T.at dT 2048 x)
      (fun o => L.at dL (2 ^ dS / 2) o) nR k s = true) h.first h.funs) (fun i hi => ⟨?_, ?_⟩)
    run start stop total
  · rw [Nat.zero_add]
    exact hi.trans_eq hl
  · rw [Nat.zero_add, Pieces.side, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some]

/-- **The reduction for the relations at the mass one**, in the form of `Pieces.Good.reduces`. The
moves are those of the list `ms`. -/
theorem LabelTests.reduces_one
    (h : LabelTests C S partsOneTwo t false R dR T dT L dL d dS n rows nT nR nO Wt A cuts)
    (tab : C.tab = tabOneTwo (t.tab 56)) {ms : List Chg} (chg : ∀ m ∈ ms, prob.one.ChgOk m)
    (mvs : t.ok 14 8 false ms = true) : Reduces C.P (sys C.tab) (C.cert S).blocks C.m :=
  h.reduces tab (fun h => absurd h Bool.false_ne_true) partsOneTwo_of
    (movesGood_one chg mvs h.box)

/-- **The reduction for the relations for every mass**, in the form of `Pieces.Good.reduces`. -/
theorem LabelTests.reduces_free
    (h : LabelTests C S partsFreeTwo t true R dR T dT L dL d dS n rows nT nR nO Wt A cuts)
    (tab : C.tab = tabFreeTwo (t.tab 56)) {ms : List Chg} (chg : ∀ m ∈ ms, prob.ChgOk m)
    (mvs : t.ok 14 8 true ms = true) (hS : C.P.D + 1 ≤ C.P.S) :
    Reduces C.P (sys C.tab) (C.cert S).blocks C.m :=
  h.reduces tab (fun _ => hS) partsFreeTwo_of (movesGood_free chg mvs h.box hS)

end

end QED.FourLoop.LoopB.NumberB

end
