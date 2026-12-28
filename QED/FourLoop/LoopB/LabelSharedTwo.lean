/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LabelConv
public import QED.FourLoop.LoopB.LabelShared
public import QED.FourLoop.LoopB.LabelTwo

/-!
# Certificates without `d` in the multipliers, over shared tables

The certificate `C` has a box with one order in `d - 4`. A box `P` with two orders does the
arithmetic, and `C.P = P.free`. A label may have a remainder, a multiple of `d - 4`, if it converges
at `d = 4`. The test `u` of one label is run only for the labels with a remainder.

* `TwoTests`: the tests of one such certificate over shared tables;
* `TwoTests.reducesIn`, `TwoTests.reducesIn_one`, `TwoTests.reducesIn_free`: **the reduction**
  modulo `d - 4`, with a remainder of convergent labels.
-/

@[expose] public section

noncomputable section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel
open QED.DimReg.GaussCert (MTab Chg)
open QED.FourLoop.LoopB.Families (sys zeroLab PTab Src MovesGood convLab infs reducesIn_two
  partsOneTwo partsFreeTwo partsOneTwo_of partsFreeTwo_of movesGood_one movesGood_free tabOneTwo
  tabFreeTwo prob)

namespace QED.FourLoop.LoopB.NumberB

variable {N : ℕ}

/-- **The tests of one certificate without `d` in the multipliers**, over shared tables whose blocks
of this certificate start at `i₀`. It has `n` rows for relations and one for each block, `rows` in
all. The box `P` does the arithmetic. -/
structure TwoTests (u : ℕ → Bool) (C : Pieces N) (S : Fin N → Side)
    (P : QED.Algebra.RowCert.Box) (p : PTab) (t : MTab) (T : BT Term) (dT : B32 (B8 Term))
    (L : BT Src) (dL : B32 (B8 Src)) (dS nR nB nO i₀ : ℕ) (R : BT ByLabel.Row)
    (dR : B32 (B8 ByLabel.Row)) (d n rows Wt : ℕ) (A : ℕ) (cuts : List (ℕ × ℕ)) : Prop where
  /-- The box has two orders in `d - 4`. -/
  two : P.E = 2
  /-- The table of rows, joined from its parts by `RowsPart.nd`. -/
  rowPart : RowsPart P.cfgFree (infs p t n i₀ nO fun o => L.at dL (2 ^ dS / 2) o) rows dR R d 0 0 Wt
  /-- The table of rows has room for all rows. -/
  rowSize : Nat.ble rows (Nat.mul (nat_lit 256) (Nat.pow (nat_lit 2) d)) = true
  /-- The number of the rows. -/
  count : Nat.beq rows (Nat.add n C.size) = true
  /-- The blocks are in the shared list. -/
  room : Nat.ble (Nat.add i₀ C.size) nB = true
  /-- The rows of the blocks. -/
  blocks : blocksOk P.cfgFree (fun j => R.at dR (2 ^ d / 2) j)
    ((List.range C.m).flatMap (C.cert S).blocks) n (nR + i₀) = true
  /-- The coefficients of the blocks have at most the degree one in `d`. -/
  deg : degOk ((List.range C.m).flatMap (C.cert S).blocks) = true
  /-- The pieces of the labels, one for each cut. -/
  labels : PiecesOf (fun A B W ls => checkBy (act P.cfg R dR (2 ^ d / 2) T dT)
    (zeroBy P.cfg.isZ P.free.cfg.isZ (zeroR u)) (zeroR zeroLab) ((rows + 1) * 2 ^ 20) A B W ls =
      true) A cuts
  /-- The comparison for the whole certificate. -/
  cut : cutsOk P A cuts Wt = true

variable {u : ℕ → Bool} {C : Pieces N} {S : Fin N → Side} {P : QED.Algebra.RowCert.Box}
  {p : PTab} {t : MTab} {fr : Bool} {T : BT Term} {dT : B32 (B8 Term)} {L : BT Src}
  {dL : B32 (B8 Src)} {dS nT nR nB nO i₀ : ℕ} {R : BT ByLabel.Row} {dR : B32 (B8 ByLabel.Row)}
  {d n rows Wt A : ℕ} {cuts : List (ℕ × ℕ)}

/-- **The reduction of one certificate without `d` in the multipliers.** The labels of the remainder
converge at `d = 4`. -/
theorem TwoTests.reducesIn
    (h : TwoTests u C S P p t T dT L dL dS nR nB nO i₀ R dR d n rows Wt A cuts)
    (hu : ∀ L, u L = true → convLab L = true) (hP : C.P = P.free)
    (hs : SharedTests p t fr T dT L dL dS nT nR nB nO)
    (ha : SidesOk P T dT L dL dS nR nB) (hb : BlockTests C S P T dT L dL dS nR i₀)
    {T₀ : QED.Algebra.RowCert.Tab} (tab : C.tab = .nd T₀ (t.tab 56))
    (free : fr = true → P.D + 1 ≤ P.S) (parts : p.Of T₀)
    (moves : MovesGood P (sys (.nd T₀ (t.tab 56))) t) :
    ReducesIn C.P (sys C.tab) (fun L => convLab L = true) (C.cert S).blocks C.m := by
  obtain ⟨box, K, b, W, ls, run, start, stop, total⟩ := h.labels.exists_run h.cut
  obtain ⟨r1, r2⟩ := rows_of_part h.rowPart h.rowSize
  have hl : ((List.range C.m).flatMap (C.cert S).blocks).length = C.size :=
    length_flatMap (C.length_blocks S) C.m
  obtain ⟨s, sides, mine⟩ := exists_sides h.room ha hb
  rw [tab, hP]
  exact (reducesIn_two (i₀ := i₀) box h.two free parts moves hs.noTerm
    ((Nat.eq_of_beq_eq_true h.count).trans (congrArg (n + ·) hl.symm)) r1 r2 h.blocks hs.terms
    hs.srcs sides mine h.deg run start stop total).mono hu

/-- The reduction for the relations at the mass one. -/
theorem TwoTests.reducesIn_one
    (h : TwoTests u C S P partsOneTwo t T dT L dL dS nR nB nO i₀ R dR d n rows Wt A cuts)
    (hu : ∀ L, u L = true → convLab L = true) (hP : C.P = P.free)
    (hs : SharedTests partsOneTwo t false T dT L dL dS nT nR nB nO)
    (ha : SidesOk P T dT L dL dS nR nB) (hb : BlockTests C S P T dT L dL dS nR i₀)
    (tab : C.tab = tabOneTwo (t.tab 56)) {ms : List Chg} (chg : ∀ m ∈ ms, prob.one.ChgOk m)
    (mvs : t.ok 14 8 false ms = true) :
    ReducesIn C.P (sys C.tab) (fun L => convLab L = true) (C.cert S).blocks C.m :=
  h.reducesIn hu hP hs ha hb tab (fun h => absurd h Bool.false_ne_true) partsOneTwo_of
    (movesGood_one chg mvs (h.labels.exists_run h.cut).1)

/-- The reduction for the relations for every mass. -/
theorem TwoTests.reducesIn_free
    (h : TwoTests u C S P partsFreeTwo t T dT L dL dS nR nB nO i₀ R dR d n rows Wt A cuts)
    (hu : ∀ L, u L = true → convLab L = true) (hP : C.P = P.free)
    (hs : SharedTests partsFreeTwo t true T dT L dL dS nT nR nB nO)
    (ha : SidesOk P T dT L dL dS nR nB) (hb : BlockTests C S P T dT L dL dS nR i₀)
    (tab : C.tab = tabFreeTwo (t.tab 56)) {ms : List Chg} (chg : ∀ m ∈ ms, prob.ChgOk m)
    (mvs : t.ok 14 8 true ms = true) (hS : P.D + 1 ≤ P.S) :
    ReducesIn C.P (sys C.tab) (fun L => convLab L = true) (C.cert S).blocks C.m :=
  h.reducesIn hu hP hs ha hb tab (fun _ => hS) partsFreeTwo_of
    (movesGood_free chg mvs (h.labels.exists_run h.cut).1 hS)

end QED.FourLoop.LoopB.NumberB

end
