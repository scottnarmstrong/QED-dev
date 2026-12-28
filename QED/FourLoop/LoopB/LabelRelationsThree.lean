/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LabelNumber
public import QED.FourLoop.LoopB.LabelRelations
public import QED.FourLoop.LoopB.TablesThree

/-!
# The relations of the families 5, 6 and 7 for certificates by labels

* `partsOneThree`, `partsFreeThree`: the tables of the terms for `tabOneThree` and `tabFreeThree`;
* `partsOneThree_of`, `partsFreeThree_of`: they describe the relations of integration by parts in
  these two tables. The templates of the moves are those of `movesGood_one` and `movesGood_free`;
* `LabelTests.reduces_oneThree`, `LabelTests.reduces_freeThree`: the reduction of a certificate in
  pieces from the tests by labels.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Families

open QED.Algebra.RowCert
open QED.DimReg.GaussCert hiding Tab

part_table one5P one5 5

part_table one6P one6 6

part_table one7P one7 7

part_table free5P free5 5

part_table free6P free6 6

part_table free7P free7 7

/-- The relations of integration by parts in `tabOneThree`. -/
noncomputable def partsOneThree : PTab :=
  .nd (.nd .nil (.nd .nil one6P)) (.nd (.nd .nil one5P) (.nd .nil one7P))

/-- The relations of integration by parts in `tabFreeThree`. -/
noncomputable def partsFreeThree : PTab :=
  .nd (.nd .nil (.nd .nil free6P)) (.nd (.nd .nil free5P) (.nd .nil free7P))

theorem partsOneThree_of : partsOneThree.Of
    (.nd (.nd .nil (.nd .nil one6)) (.nd (.nd .nil one5) (.nd .nil one7))) :=
  ⟨⟨trivial, trivial, one6P.of⟩, ⟨trivial, one5P.of⟩, trivial, one7P.of⟩

theorem partsFreeThree_of : partsFreeThree.Of
    (.nd (.nd .nil (.nd .nil free6)) (.nd (.nd .nil free5) (.nd .nil free7))) :=
  ⟨⟨trivial, trivial, free6P.of⟩, ⟨trivial, free5P.of⟩, trivial, free7P.of⟩

end QED.FourLoop.LoopB.Families

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel
open QED.DimReg.GaussCert (MTab Chg)
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumberB

variable {N : ℕ} {C : Pieces N} {S : Fin N → Side} {t : MTab}
  {R : BT ByLabel.Row} {dR : B32 (B8 ByLabel.Row)} {T : BT Term} {dT : B32 (B8 Term)}
  {L : BT Src} {dL : B32 (B8 Src)} {d dS n rows nT nR nO Wt A : ℕ} {cuts : List (ℕ × ℕ)}

/-- **The reduction for the relations at the mass one**, families `5`, `6` and `7`. -/
theorem LabelTests.reduces_oneThree
    (h : LabelTests C S partsOneThree t false R dR T dT L dL d dS n rows nT nR nO Wt A cuts)
    (tab : C.tab = tabOneThree (t.tab 56)) {ms : List Chg} (chg : ∀ m ∈ ms, prob.one.ChgOk m)
    (mvs : t.ok 14 8 false ms = true) : Reduces C.P (sys C.tab) (C.cert S).blocks C.m :=
  h.reduces tab (fun h => absurd h Bool.false_ne_true) partsOneThree_of
    (movesGood_one chg mvs h.box)

/-- **The reduction for the relations for every mass**, families `5`, `6` and `7`. -/
theorem LabelTests.reduces_freeThree
    (h : LabelTests C S partsFreeThree t true R dR T dT L dL d dS n rows nT nR nO Wt A cuts)
    (tab : C.tab = tabFreeThree (t.tab 56)) {ms : List Chg} (chg : ∀ m ∈ ms, prob.ChgOk m)
    (mvs : t.ok 14 8 true ms = true) (hS : C.P.D + 1 ≤ C.P.S) :
    Reduces C.P (sys C.tab) (C.cert S).blocks C.m :=
  h.reduces tab (fun _ => hS) partsFreeThree_of (movesGood_free chg mvs h.box hS)

end QED.FourLoop.LoopB.NumberB
