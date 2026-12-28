/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LabelRelationsThree
public import QED.FourLoop.LoopB.LabelSharedTwo
public import QED.FourLoop.LoopB.Tables

/-!
# The relations of all eight families for certificates by labels

* `partsFree`: the table of the terms for `tabFree`, with `partsFree_of`;
* `TwoTests.reducesIn_all`: the reduction of a certificate without `d` in the multipliers over
  shared tables, for the relations of all families and every mass.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Families

open QED.Algebra.RowCert
open QED.DimReg.GaussCert hiding Tab

part_table free0P free0 0

part_table free1P free1 1

part_table free2P free2 2

/-- The relations of integration by parts in `tabFree`. -/
noncomputable def partsFree : PTab :=
  .nd (.nd (.nd free0P free4P) (.nd free2P free6P)) (.nd (.nd free1P free5P) (.nd free3P free7P))

theorem partsFree_of : partsFree.Of
    (.nd (.nd (.nd free0 free4) (.nd free2 free6)) (.nd (.nd free1 free5) (.nd free3 free7))) :=
  ⟨⟨⟨free0P.of, free4P.of⟩, free2P.of, free6P.of⟩, ⟨free1P.of, free5P.of⟩, free3P.of, free7P.of⟩

/-- The conditions of the table of all relations, with a table of changes that are good for every
mass. -/
theorem tabFree_moves {cs : List Chg} {t : MTab} {P : QED.Algebra.RowCert.Box}
    (hc : ∀ c ∈ cs, prob.ChgOk c) (hP : P.D + 1 ≤ P.S) (ht : t.ok 14 8 true cs = true) :
    (tabFree (t.tab 56)).All (OpFree P) :=
  tabFree_all hP (moves_free hc hP ht)

end QED.FourLoop.LoopB.Families

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel
open QED.DimReg.GaussCert (MTab Chg)
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumberB

variable {N : ℕ} {u : ℕ → Bool} {C : Pieces N} {S : Fin N → Side} {P : QED.Algebra.RowCert.Box}
  {t : MTab} {T : BT Term} {dT : B32 (B8 Term)} {L : BT Src} {dL : B32 (B8 Src)}
  {dS nT nR nB nO i₀ : ℕ} {R : BT ByLabel.Row} {dR : B32 (B8 ByLabel.Row)} {d n rows Wt A : ℕ}
  {cuts : List (ℕ × ℕ)}

/-- The reduction for the relations of all families, for every mass. -/
theorem TwoTests.reducesIn_all
    (h : TwoTests u C S P partsFree t T dT L dL dS nR nB nO i₀ R dR d n rows Wt A cuts)
    (hu : ∀ L, u L = true → convLab L = true) (hP : C.P = P.free)
    (hs : SharedTests partsFree t true T dT L dL dS nT nR nB nO)
    (ha : SidesOk P T dT L dL dS nR nB) (hb : BlockTests C S P T dT L dL dS nR i₀)
    (tab : C.tab = tabFree (t.tab 56)) {ms : List Chg} (chg : ∀ m ∈ ms, prob.ChgOk m)
    (mvs : t.ok 14 8 true ms = true) (hS : P.D + 1 ≤ P.S) :
    ReducesIn C.P (sys C.tab) (fun L => convLab L = true) (C.cert S).blocks C.m :=
  h.reducesIn hu hP hs ha hb tab (fun _ => hS) partsFree_of
    (movesGood_free chg mvs (h.labels.exists_run h.cut).1 hS)

end QED.FourLoop.LoopB.NumberB
