/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.LabelPiecesIn
public import QED.FourLoop.LoopB.LabelNumber

/-!
# Many certificates by labels with one table of terms

The certificates of a system use the same relations. So they share the table of terms and the list
of the templates, which are tested once. The list has the blocks of all certificates, one
certificate after the other. Each certificate has its own box, rows, multipliers and labels, and
the number `i₀` of its first block.

* `SharedTests`: the tests of the shared tables, which do not depend on a box;
* `BlockTests`: the blocks of one certificate are the blocks `i₀, i₀ + 1, …` of the list;
* `BlockTests.toBox`: **the same for any other box**, if the coefficients of the combinations are
  integers;
* `SidesOk`: every block of the list has been compared with a combination, and `sides_of_starts`:
  this holds if the blocks of the certificates follow each other;
* `CertTests`, `CertTestsIn`: the tests of one certificate, also with a second test of the labels;
* `CertTests.reduces`, `CertTests.reduces_one`, `CertTests.reduces_free`: **the reduction** in the
  form of `Pieces.Good.reduces`.

The polynomials of the blocks are stored as numbers for a box `P`. If they are integers, then the
numbers are the same for every box, and certificates with different boxes can use the same tables.
-/

@[expose] public section

noncomputable section

open Finset
open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel
open QED.Algebra.CompactCert (force_eq)
open QED.DimReg.GaussCert (MTab Chg)
open QED.FourLoop.LoopB.Families (sys zeroLab PTab Src MovesGood infs srcsOk blockSrcOk
  reduces_of_sources partsOneTwo partsFreeTwo partsOneTwo_of partsFreeTwo_of movesGood_one
  movesGood_free tabOneTwo tabFreeTwo prob)

namespace QED.FourLoop.LoopB.NumberB

variable {N : ℕ}

/-! ### Combinations with integers as coefficients -/

/-- The coefficients of the combination are integers. -/
def constSide (s : Side) : Bool :=
  s.all fun u => u.2.all fun v => Nat.beq v.1 0 && Nat.beq v.2.1 0

theorem polyRun_const {c c' : Cfg} {r r' : ℕ} {k : Nat → Nat → Nat → Nat → Bool} : ∀ {p : Poly},
    (p.all fun v => Nat.beq v.1 0 && Nat.beq v.2.1 0) = true → ∀ v n v' n' : ℕ,
      polyRun c r k p v n v' n' = polyRun c' r' k p v n v' n'
  | [], _, _, _, _, _ => rfl
  | (i, j, a) :: p, h, v, n, v', n' => by
    rw [List.all_cons, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain rfl : i = 0 := Nat.eq_of_beq_eq_true h.1.1
    obtain rfl : j = 0 := Nat.eq_of_beq_eq_true h.1.2
    cases a with
    | ofNat a => exact polyRun_const h.2 _ _ _ _
    | negSucc a => exact polyRun_const h.2 _ _ _ _

theorem bkRun_const {c c' : Cfg} {r r' b : ℕ} {u : ℕ × Poly} {k : Nat → Bool}
    (h : (u.2.all fun v => Nat.beq v.1 0 && Nat.beq v.2.1 0) = true) (x : Term) :
    bkRun c r b u x k = bkRun c' r' b u x k := by
  cases x with
  | bk d p q p' q' => simp only [bkRun, polyRun_const (c := c) (c' := c') (r := r) (r' := r') h]
  | _ => rfl

theorem sideRun_const {c c' : Cfg} {r r' b q₁ w : ℕ} {look : ℕ → Term} : ∀ {s : Side},
    constSide s = true → ∀ q m : ℕ,
      sideRun c r b look q₁ w s q m = sideRun c' r' b look q₁ w s q m
  | [], _, _, _ => rfl
  | u :: s, h, q, m => by
    rw [constSide, List.all_cons, Bool.and_eq_true] at h
    refine (bkRun_const (c' := c') (r' := r') h.1 _).trans ?_
    refine congrArg (bkRun c' r' b u (look q)) (funext fun n => ?_)
    rw [force_eq, force_eq, force_eq, force_eq]
    exact sideRun_const h.2 _ _

/-- The test of a block with integers as coefficients is the same for every box. -/
theorem blockSrcOk_const {P P' : QED.Algebra.RowCert.Box} {look : ℕ → Term} {src : ℕ → Src}
    {nR i : ℕ} {s : Side} (hs : constSide s = true) (hP : P'.D ≤ P'.S)
    (h : blockSrcOk P look src nR i s = true) : blockSrcOk P' look src nR i s = true := by
  rw [blockSrcOk] at h ⊢
  cases hx : src (Nat.add nR i) with
  | bk i' q n w =>
    rw [hx] at h
    obtain ⟨h1, h⟩ := of_cif h
    obtain ⟨h2, h⟩ := of_cif h
    obtain ⟨-, h⟩ := of_cif h
    simp only [force_eq] at h
    simp only [h1, sideOk, h2, Nat.ble_eq_true_of_le hP, force_eq]
    exact (sideRun_const hs _ _).symm.trans h
  | _ => rw [hx] at h; exact absurd h Bool.false_ne_true

/-! ### The tests -/

/-- The number of the blocks of a certificate. -/
def Pieces.size (C : Pieces N) : ℕ := Nat.mul C.m (Nat.succ C.l)

/-- **The blocks of one certificate** are the blocks `i₀, i₀ + 1, …` of the shared list. -/
structure BlockTests (C : Pieces N) (S : Fin N → Side) (P : QED.Algebra.RowCert.Box) (T : BT Term)
    (dT : B32 (B8 Term)) (L : BT Src) (dL : B32 (B8 Src)) (dS nR i₀ : ℕ) : Prop where
  /-- The first block of each piece is its part of the combination. -/
  first : ∀ i < C.m, blockSrcOk P (fun x => T.at dT 2048 x)
    (fun o => L.at dL (2 ^ dS / 2) o) nR (i₀ + i * (C.l + 1)) (C.bp i) = true
  /-- The other blocks of each piece are the functions which belong to it. -/
  funs : ∀ i < C.m, ∀ j : Fin C.l, blockSrcOk P (fun x => T.at dT 2048 x)
    (fun o => L.at dL (2 ^ dS / 2) o) nR (i₀ + (i * (C.l + 1) + (j + 1)))
      (if i = C.home j then S (C.σ j) else []) = true

/-- **The tests of the shared tables.** There are `nT` terms, `nO` templates and `nB` blocks, and
the first block has the template `nR`. -/
structure SharedTests (p : PTab) (t : MTab) (fr : Bool)
    (T : BT Term) (dT : B32 (B8 Term)) (L : BT Src) (dL : B32 (B8 Src))
    (dS nT nR nB nO : ℕ) : Prop where
  /-- The missing entries of the table of terms are no terms. -/
  noTerm : ∀ i, blockAt i dT = .none
  /-- The end of the table of terms. -/
  terms : termsOk T nT = true
  /-- The list of the templates. -/
  srcs : srcsOk fr p t (fun x => T.at dT 2048 x) nT nR nB L dS nO = true

/-- Every block of the list has been compared with a combination. -/
def SidesOk (P : QED.Algebra.RowCert.Box) (T : BT Term) (dT : B32 (B8 Term)) (L : BT Src)
    (dL : B32 (B8 Src)) (dS nR nB : ℕ) : Prop :=
  ∀ i < nB, ∃ s : Side, blockSrcOk P (fun x => T.at dT 2048 x)
    (fun o => L.at dL (2 ^ dS / 2) o) nR i s = true

/-- **The tests of the rows of one certificate** over shared tables, whose blocks start at `i₀`. It
has `n` rows for relations and one for each block, `rows` in all. -/
structure RowTests (C : Pieces N) (S : Fin N → Side) (p : PTab) (t : MTab) (L : BT Src)
    (dL : B32 (B8 Src)) (dS nR nB nO i₀ : ℕ) (R : BT ByLabel.Row) (dR : B32 (B8 ByLabel.Row))
    (d n rows Wt : ℕ) : Prop where
  /-- The table of rows, joined from its parts by `RowsPart.nd`. -/
  rowPart : RowsPart C.P.cfg (infs p t n i₀ nO fun o => L.at dL (2 ^ dS / 2) o) rows dR R d 0 0 Wt
  /-- The table of rows has room for all rows. -/
  rowSize : Nat.ble rows (Nat.mul (nat_lit 256) (Nat.pow (nat_lit 2) d)) = true
  /-- The number of the rows. -/
  count : Nat.beq rows (Nat.add n C.size) = true
  /-- The blocks are in the shared list. -/
  room : Nat.ble (Nat.add i₀ C.size) nB = true
  /-- The rows of the blocks. -/
  blocks : blocksOk C.P.cfg (fun j => R.at dR (2 ^ d / 2) j)
    ((List.range C.m).flatMap (C.cert S).blocks) n (nR + i₀) = true

/-- **The tests of one certificate** over shared tables. -/
structure CertTests (C : Pieces N) (S : Fin N → Side) (p : PTab) (t : MTab)
    (T : BT Term) (dT : B32 (B8 Term)) (L : BT Src) (dL : B32 (B8 Src)) (dS nR nB nO i₀ : ℕ)
    (R : BT ByLabel.Row) (dR : B32 (B8 ByLabel.Row)) (d n rows Wt : ℕ)
    (A : ℕ) (cuts : List (ℕ × ℕ)) : Prop
    extends RowTests C S p t L dL dS nR nB nO i₀ R dR d n rows Wt where
  /-- The pieces of the labels, one for each cut. -/
  labels : LabelPieces (act C.P.cfg R dR (2 ^ d / 2) T dT) C.P.cfg.isZ (zeroR zeroLab)
    ((rows + 1) * 2 ^ 20) A cuts
  /-- The comparison for the whole certificate. -/
  cut : cutsOk C.P A cuts Wt = true

/-- **The tests of one certificate** over shared tables, with a second test `u` of the lists of
labels. -/
structure CertTestsIn (u : List Labs → Bool) (C : Pieces N) (S : Fin N → Side) (p : PTab)
    (t : MTab) (T : BT Term) (dT : B32 (B8 Term)) (L : BT Src) (dL : B32 (B8 Src))
    (dS nR nB nO i₀ : ℕ) (R : BT ByLabel.Row) (dR : B32 (B8 ByLabel.Row)) (d n rows Wt : ℕ)
    (A : ℕ) (cuts : List (ℕ × ℕ)) : Prop
    extends RowTests C S p t L dL dS nR nB nO i₀ R dR d n rows Wt where
  /-- The pieces of the labels, one for each cut. -/
  labels : LabelPiecesIn u (act C.P.cfg R dR (2 ^ d / 2) T dT) C.P.cfg.isZ (zeroR zeroLab)
    ((rows + 1) * 2 ^ 20) A cuts
  /-- The comparison for the whole certificate. -/
  cut : cutsOk C.P A cuts Wt = true

section

variable {C : Pieces N} {S : Fin N → Side} {P : QED.Algebra.RowCert.Box} {p : PTab} {t : MTab}
  {fr : Bool} {T : BT Term} {dT : B32 (B8 Term)} {L : BT Src} {dL : B32 (B8 Src)}
  {dS nT nR nB nO i₀ : ℕ} {R : BT ByLabel.Row} {dR : B32 (B8 ByLabel.Row)} {d n rows Wt A : ℕ}
  {cuts : List (ℕ × ℕ)}

/-- All blocks of the certificate are compared. -/
theorem BlockTests.side (h : BlockTests C S P T dT L dL dS nR i₀) :
    ∀ k < C.size, blockSrcOk P (fun x => T.at dT 2048 x)
      (fun o => L.at dL (2 ^ dS / 2) o) nR (i₀ + k) (C.side S k) = true :=
  C.sides S (Q := fun k s => blockSrcOk P (fun x => T.at dT 2048 x)
    (fun o => L.at dL (2 ^ dS / 2) o) nR (i₀ + k) s = true) h.first h.funs

/-- **The comparison of the blocks holds for any other box** if the coefficients of the
combinations are integers. -/
theorem BlockTests.toBox (h : BlockTests C S P T dT L dL dS nR i₀)
    (hb : ∀ i < C.m, constSide (C.bp i) = true) (hS : ∀ j, constSide (S j) = true)
    {P' : QED.Algebra.RowCert.Box} (hP : P'.D ≤ P'.S) :
    BlockTests C S P' T dT L dL dS nR i₀ where
  first i hi := blockSrcOk_const (hb i hi) hP (h.first i hi)
  funs i hi j := blockSrcOk_const (by
    split_ifs
    · exact hS _
    · rfl) hP (h.funs i hi j)

/-- The starts `st c` of the certificates `c < K` follow each other. -/
def startsOk (size st : ℕ → ℕ) (K nB : ℕ) : Bool :=
  cif Nat.beq (st 0) 0 then cif Nat.beq (st K) nB then
    Nat.rec (motive := fun _ => Bool) true
      (fun c ih => cif Nat.beq (st (Nat.succ c)) (Nat.add (st c) (size c)) then ih else false) K
  else false else false

/-- **Every block is compared** if the blocks of the certificates `C c`, for `c < K`, follow each
other and are compared. -/
theorem sides_of_starts {D : ℕ → Pieces N} {st : ℕ → ℕ} {K : ℕ}
    (hs : startsOk (fun c => (D c).size) st K nB = true)
    (h : ∀ c < K, BlockTests (D c) S P T dT L dL dS nR (st c)) :
    SidesOk P T dT L dL dS nR nB := by
  obtain ⟨h1, h4⟩ := of_cif hs
  obtain ⟨h2, hr⟩ := of_cif h4
  have h1 : st 0 = 0 := Nat.eq_of_beq_eq_true h1
  rw [← Nat.eq_of_beq_eq_true h2]
  clear h2 h4 hs
  induction K with
  | zero => intro i hi; rw [h1] at hi; exact absurd hi (Nat.not_lt_zero i)
  | succ K ih =>
    obtain ⟨h3, hr'⟩ := of_cif hr
    have h3 : st (K + 1) = st K + (D K).size := Nat.eq_of_beq_eq_true h3
    intro i hi
    by_cases hK : i < st K
    · exact ih (fun c hc => h c (hc.trans K.lt_succ_self)) hr' i hK
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hK)
      exact ⟨_, (h K K.lt_succ_self).side k (by omega)⟩

theorem CertTestsIn.toCertTests {u : List Labs → Bool}
    (h : CertTestsIn u C S p t T dT L dL dS nR nB nO i₀ R dR d n rows Wt A cuts) :
    CertTests C S p t T dT L dL dS nR nB nO i₀ R dR d n rows Wt A cuts :=
  { h.toRowTests with labels := h.labels.pieces, cut := h.cut }

/-- The combinations of all blocks: those of this certificate, and any for the others. -/
theorem exists_sides (room : Nat.ble (Nat.add i₀ C.size) nB = true)
    (ha : SidesOk P T dT L dL dS nR nB) (hb : BlockTests C S P T dT L dL dS nR i₀) :
    ∃ s : ℕ → Side, (∀ i < nB, blockSrcOk P (fun x => T.at dT 2048 x)
      (fun o => L.at dL (2 ^ dS / 2) o) nR i (s i) = true) ∧
        ∀ (i : ℕ) (hi : i < ((List.range C.m).flatMap (C.cert S).blocks).length),
          i₀ + i < nB ∧ ((List.range C.m).flatMap (C.cert S).blocks)[i].2 = s (i₀ + i) := by
  classical
  have hl : ((List.range C.m).flatMap (C.cert S).blocks).length = C.size :=
    length_flatMap (C.length_blocks S) C.m
  have hr : i₀ + C.size ≤ nB := Nat.le_of_ble_eq_true room
  choose! s hs' using ha
  refine ⟨fun i => if i₀ ≤ i ∧ i < i₀ + C.size then C.side S (i - i₀) else s i,
    fun i hi => ?_, fun i hi => ⟨?_, ?_⟩⟩
  · dsimp only
    split_ifs with hi'
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi'.1
      rw [Nat.add_sub_cancel_left]
      exact hb.side k (by omega)
    · exact hs' i hi
  · omega
  · dsimp only
    rw [ite_eq_left ⟨Nat.le_add_right _ _, by omega⟩, Nat.add_sub_cancel_left, Pieces.side,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- **The reduction of one certificate over shared tables.** -/
theorem CertTests.reduces (h : CertTests C S p t T dT L dL dS nR nB nO i₀ R dR d n rows Wt A cuts)
    (hs : SharedTests p t fr T dT L dL dS nT nR nB nO)
    (ha : SidesOk C.P T dT L dL dS nR nB) (hb : BlockTests C S C.P T dT L dL dS nR i₀)
    {T₀ : QED.Algebra.RowCert.Tab} (tab : C.tab = .nd T₀ (t.tab 56))
    (free : fr = true → C.P.D + 1 ≤ C.P.S) (parts : p.Of T₀)
    (moves : MovesGood C.P (sys (.nd T₀ (t.tab 56))) t) :
    Reduces C.P (sys C.tab) (C.cert S).blocks C.m := by
  obtain ⟨box, K, b, W, ls, run, start, stop, total⟩ := h.labels.exists_run h.cut
  obtain ⟨r1, r2⟩ := rows_of_part h.rowPart h.rowSize
  have hl : ((List.range C.m).flatMap (C.cert S).blocks).length = C.size :=
    length_flatMap (C.length_blocks S) C.m
  obtain ⟨s, sides, mine⟩ := exists_sides h.room ha hb
  rw [tab]
  exact reduces_of_sources (i₀ := i₀) box free parts moves hs.noTerm
    ((Nat.eq_of_beq_eq_true h.count).trans (congrArg (n + ·) hl.symm)) r1 r2 h.blocks hs.terms
    hs.srcs sides mine run start stop total

/-- The reduction for the relations at the mass one. -/
theorem CertTests.reduces_one
    (h : CertTests C S partsOneTwo t T dT L dL dS nR nB nO i₀ R dR d n rows Wt A cuts)
    (hs : SharedTests partsOneTwo t false T dT L dL dS nT nR nB nO)
    (ha : SidesOk C.P T dT L dL dS nR nB) (hb : BlockTests C S C.P T dT L dL dS nR i₀)
    (tab : C.tab = tabOneTwo (t.tab 56)) {ms : List Chg} (chg : ∀ m ∈ ms, prob.one.ChgOk m)
    (mvs : t.ok 14 8 false ms = true) :
    Reduces C.P (sys C.tab) (C.cert S).blocks C.m :=
  h.reduces hs ha hb tab (fun h => absurd h Bool.false_ne_true) partsOneTwo_of
    (movesGood_one chg mvs (h.labels.exists_run h.cut).1)

/-- The reduction for the relations for every mass. -/
theorem CertTests.reduces_free
    (h : CertTests C S partsFreeTwo t T dT L dL dS nR nB nO i₀ R dR d n rows Wt A cuts)
    (hs : SharedTests partsFreeTwo t true T dT L dL dS nT nR nB nO)
    (ha : SidesOk C.P T dT L dL dS nR nB) (hb : BlockTests C S C.P T dT L dL dS nR i₀)
    (tab : C.tab = tabFreeTwo (t.tab 56)) {ms : List Chg} (chg : ∀ m ∈ ms, prob.ChgOk m)
    (mvs : t.ok 14 8 true ms = true) (hS : C.P.D + 1 ≤ C.P.S) :
    Reduces C.P (sys C.tab) (C.cert S).blocks C.m :=
  h.reduces hs ha hb tab (fun _ => hS) partsFreeTwo_of
    (movesGood_free chg mvs (h.labels.exists_run h.cut).1 hS)

end

end QED.FourLoop.LoopB.NumberB

end
