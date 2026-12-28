/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.LabelCore

/-!
# A set of labels which are tested once

Many certificates need the same expensive test for the same labels. The labels are stored in a
binary search tree, the test is run once for each of them, and the certificates look them up.

* `LabSet.has`: **the look-up**, which the kernel evaluates;
* `LabSet.All`, `LabSet.all`: every label of the tree passes the test, as a proposition and as a
  program. A large tree is cut into named parts, and `LabSet.All.node` joins them;
* `LabSet.All.has`: **a label which is found passes the test**. For this the tree need not be
  sorted; a tree in the wrong order only misses labels.
-/

@[expose] public section

namespace QED.Algebra.RowCert

open QED.Algebra.CompactCert (rec_eq)

/-- A binary search tree of labels. -/
inductive LabSet where
  /-- No label. -/
  | nil
  /-- The label `L`, with the smaller labels in `s` and the larger ones in `t`. -/
  | node (s : LabSet) (L : Nat) (t : LabSet)

/-- **The look-up of a label.** -/
noncomputable def LabSet.has (S : LabSet) (L : Nat) : Bool :=
  LabSet.rec (motive := fun _ => Bool) false (fun _ k _ hs ht =>
    cif Nat.beq L k then true else cif Nat.blt L k then hs else ht) S

/-- Every label passes the test `u`. -/
def LabSet.All (u : ℕ → Bool) : LabSet → Prop
  | nil => True
  | node s L t => s.All u ∧ u L = true ∧ t.All u

/-- The test `u` for every label, as a program. -/
noncomputable def LabSet.all (u : Nat → Bool) (S : LabSet) : Bool :=
  LabSet.rec (motive := fun _ => Bool) true (fun _ k _ hs ht =>
    cif u k then cif hs then ht else false else false) S

variable {u : ℕ → Bool}

theorem LabSet.All.node {s t : LabSet} {L : ℕ} (hs : s.All u) (hL : u L = true) (ht : t.All u) :
    (LabSet.node s L t).All u := ⟨hs, hL, ht⟩

/-- An accepted part of the tree. -/
theorem LabSet.All.of_all : ∀ {S : LabSet}, S.all u = true → S.All u
  | .nil, _ => trivial
  | .node s L t, h => by
    have h' : (cif u L then cif s.all u then t.all u else false else false) = true := h
    rw [rec_eq, rec_eq] at h'
    split_ifs at h' with h1 h2
    exact ⟨of_all h2, h1, of_all h'⟩

/-- **A label which is found passes the test.** -/
theorem LabSet.All.has : ∀ {S : LabSet}, S.All u → ∀ L, S.has L = true → u L = true
  | .nil, _, _, h => absurd h Bool.false_ne_true
  | .node s k t, hS, L, h => by
    have h' : (cif Nat.beq L k then true else cif Nat.blt L k then s.has L else t.has L) = true := h
    rw [rec_eq, rec_eq] at h'
    split_ifs at h' with h1 h2
    · rw [Nat.eq_of_beq_eq_true h1]
      exact hS.2.1
    · exact All.has hS.1 L h'
    · exact All.has hS.2.2 L h'

end QED.Algebra.RowCert

end
