/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.LineLanesRun
public import QED.FourLoop.LoopB.LabelConv

/-!
# A fast test of the convergence of labels at `d = 4`

The labels of the certificates have few patterns: the family, the lines with positive powers, and
the numerators. For each pattern the kernel computes the numbers of `CvLeaf` once and compares them.
They are stored in a binary search tree. The test of a label finds its pattern and compares all
inequalities of the power counting at once.

* `CvSet`, `CvSet.has`: the tree, and **the test of a label**;
* `leafOk`, `LeafGood.of_run`: the test of the numbers of one pattern;
* `CvSet.All`: the numbers in the tree belong to their base labels;
* `CvSet.All.convLab`: **a label which passes the test passes `Families.convLab`**.
-/

@[expose] public section

open QED.Algebra.CompactCert (force force_eq rec_eq)
open QED.DimReg.GaussCert (CvAux CvLeaf)
open QED.FourLoop.LoopB.Families (prob baseTable convLab)

namespace QED.FourLoop.LoopB

/-- A binary search tree of patterns, in the order of their base labels. -/
inductive CvSet where
  /-- No pattern. -/
  | nil
  /-- The pattern `l`, with the smaller base labels in `s` and the larger ones in `t`. -/
  | node (s : CvSet) (l : CvLeaf) (t : CvSet)

noncomputable section

/-- The label with the power one for each line with a positive power, and with the same family and
numerators. The proofs do not use this; a wrong value only misses labels. -/
def baseLabel (κ : Nat) : Nat :=
  force (Nat.mul 7 (Nat.shiftRight (Nat.land (Nat.add κ 0x11111111111111) 0x88888888888888) 3))
    fun z => Nat.sub κ (Nat.land (Nat.sub κ z) z)

/-- The test of a label whose base label is `q`. -/
def CvSet.look (S : CvSet) (q κ : Nat) : Bool :=
  CvSet.rec (motive := fun _ => Bool) false (fun _ l _ hs ht =>
    cif Nat.beq q l.base then l.ok κ else cif Nat.blt q l.base then hs else ht) S

/-- **The test of a label.** -/
def CvSet.has (S : CvSet) (κ : Nat) : Bool := force (baseLabel κ) fun q => S.look q κ

/-- **The test of the numbers of a pattern**, with the data `a` for the program. -/
def leafOk (a : CvAux) (l : CvLeaf) : Bool :=
  Nat.blt (l.base / 16 ^ 14) 8 && prob.leafRun 14 baseTable a l

end

/-- The numbers of a pattern belong to its base label, and the family exists. -/
def LeafGood (l : CvLeaf) : Prop :=
  Nat.blt (l.base / 16 ^ 14) 8 = true ∧ prob.CvOk 14 baseTable l

theorem LeafGood.of_run (a : CvAux) {l : CvLeaf} (h : leafOk a l = true) : LeafGood l := by
  rw [leafOk, Bool.and_eq_true] at h
  exact ⟨h.1, .of_run h.2⟩

/-- All numbers in the tree belong to their base labels. -/
def CvSet.All : CvSet → Prop
  | nil => True
  | node s l t => s.All ∧ LeafGood l ∧ t.All

theorem CvSet.All.node {s t : CvSet} {l : CvLeaf} (hs : s.All) (hl : LeafGood l) (ht : t.All) :
    (CvSet.node s l t).All := ⟨hs, hl, ht⟩

/-- A label which passes the test of its pattern converges by power counting. -/
theorem convLab_of_leaf {l : CvLeaf} {κ : ℕ} (hl : LeafGood l) (h : l.ok κ = true) :
    convLab κ = true := by
  obtain ⟨h1, h2⟩ := hl.2.sound h
  rw [convLab, h1, hl.1, h2]
  rfl

theorem CvSet.All.of_look {q κ : ℕ} : ∀ {S : CvSet}, S.All → S.look q κ = true →
    Families.convLab κ = true
  | .nil, _, h => absurd h Bool.false_ne_true
  | .node s l t, hS, h => by
    have h' : (cif Nat.beq q l.base then l.ok κ else cif Nat.blt q l.base then s.look q κ else
      t.look q κ) = true := h
    rw [rec_eq, rec_eq] at h'
    clear h
    split_ifs at h' with h1 h2
    · exact convLab_of_leaf hS.2.1 h'
    · exact of_look hS.1 h'
    · exact of_look hS.2.2 h'

/-- **A label which passes the test passes `Families.convLab`.** -/
theorem CvSet.All.convLab {S : CvSet} (hS : S.All) (κ : ℕ) (h : S.has κ = true) :
    Families.convLab κ = true :=
  hS.of_look ((force_eq (baseLabel κ) fun q => S.look q κ).symm.trans h)

end QED.FourLoop.LoopB

end
