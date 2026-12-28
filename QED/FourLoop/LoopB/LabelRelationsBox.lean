/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LabelNumber
public import QED.FourLoop.LoopB.LabelRelationsAll
public import QED.FourLoop.LoopB.TablesBox

/-!
# The relations of the families 0, 1 and 2 for certificates by labels

* `partsOneBox`, `partsFreeBox`: the tables of the terms for `tabOneBox` and `tabFreeBox`;
* `partsOneBox_of`, `partsFreeBox_of`: they describe the relations of integration by parts in
  these two tables. The templates of the moves are those of `movesGood_one` and `movesGood_free`;
* `LabelTests.reduces_oneBox`, `LabelTests.reduces_freeBox`: the reduction of a certificate in
  pieces from the tests by labels.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Families

open QED.Algebra.RowCert
open QED.DimReg.GaussCert hiding Tab

part_table one0P one0 0

part_table one1P one1 1

part_table one2P one2 2

/-- The relations of integration by parts in `tabOneBox`. -/
noncomputable def partsOneBox : PTab :=
  .nd (.nd (.nd one0P .nil) (.nd one2P .nil)) (.nd (.nd one1P .nil) .nil)

/-- The relations of integration by parts in `tabFreeBox`. -/
noncomputable def partsFreeBox : PTab :=
  .nd (.nd (.nd free0P .nil) (.nd free2P .nil)) (.nd (.nd free1P .nil) .nil)

theorem partsOneBox_of : partsOneBox.Of
    (.nd (.nd (.nd one0 .nil) (.nd one2 .nil)) (.nd (.nd one1 .nil) .nil)) :=
  ⟨⟨⟨one0P.of, trivial⟩, one2P.of, trivial⟩, ⟨one1P.of, trivial⟩, trivial⟩

theorem partsFreeBox_of : partsFreeBox.Of
    (.nd (.nd (.nd free0 .nil) (.nd free2 .nil)) (.nd (.nd free1 .nil) .nil)) :=
  ⟨⟨⟨free0P.of, trivial⟩, free2P.of, trivial⟩, ⟨free1P.of, trivial⟩, trivial⟩

end QED.FourLoop.LoopB.Families

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel
open QED.DimReg.GaussCert (MTab Chg)
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumberB

variable {N : ℕ} {C : Pieces N} {S : Fin N → Side} {t : MTab}
  {R : BT ByLabel.Row} {dR : B32 (B8 ByLabel.Row)} {T : BT Term} {dT : B32 (B8 Term)}
  {L : BT Src} {dL : B32 (B8 Src)} {d dS n rows nT nR nO Wt A : ℕ} {cuts : List (ℕ × ℕ)}

/-- **The reduction for the relations at the mass one**, families `0`, `1` and `2`. -/
theorem LabelTests.reduces_oneBox
    (h : LabelTests C S partsOneBox t false R dR T dT L dL d dS n rows nT nR nO Wt A cuts)
    (tab : C.tab = tabOneBox (t.tab 56)) {ms : List Chg} (chg : ∀ m ∈ ms, prob.one.ChgOk m)
    (mvs : t.ok 14 8 false ms = true) : Reduces C.P (sys C.tab) (C.cert S).blocks C.m :=
  h.reduces tab (fun h => absurd h Bool.false_ne_true) partsOneBox_of
    (movesGood_one chg mvs h.box)

/-- **The reduction for the relations for every mass**, families `0`, `1` and `2`. -/
theorem LabelTests.reduces_freeBox
    (h : LabelTests C S partsFreeBox t true R dR T dT L dL d dS n rows nT nR nO Wt A cuts)
    (tab : C.tab = tabFreeBox (t.tab 56)) {ms : List Chg} (chg : ∀ m ∈ ms, prob.ChgOk m)
    (mvs : t.ok 14 8 true ms = true) (hS : C.P.D + 1 ≤ C.P.S) :
    Reduces C.P (sys C.tab) (C.cert S).blocks C.m :=
  h.reduces tab (fun _ => hS) partsFreeBox_of (movesGood_free chg mvs h.box hS)

end QED.FourLoop.LoopB.NumberB
