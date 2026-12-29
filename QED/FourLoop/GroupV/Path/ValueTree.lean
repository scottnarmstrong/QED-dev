/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.SectorSound

/-!
# Stored values in a tree

A sector takes many labels from other sectors. To find them in the lists of these sectors one after
the other costs a walk through a list for each label. Here the stored labels of a sector are also
the leaves of a binary tree, and the place of a label is a number whose binary digits lead from the
root to its leaf.

* `HaveValues.tree`: the leaves of the tree have their stored values if the list has them.
* `SectorResult.haveValues_tree`: if the labels that a sector takes from others are leaves of such a
  tree, then the stored labels of the sector have their stored values.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path

open QED.Algebra.RatCert.Replay
open QED.Algebra.CompactCert (force force_eq rec_eq)

/-- A binary tree with packed labels and their stored values at the leaves. -/
inductive ValueTree where
  | leaf (v : ℕ × StoredValue)
  | node (l r : ValueTree)

namespace ValueTree

/-- The leaves from left to right, followed by `K`. -/
noncomputable def entries (t : ValueTree) : List (ℕ × StoredValue) → List (ℕ × StoredValue) :=
  ValueTree.rec (fun v K => v :: K) (fun _ _ hl hr K => hl (hr K)) t

/-- The leaf at the end of the way `i`: the last binary digit of `i` says whether the way goes to
the left (0) or to the right (1), the other digits are the way from there. -/
noncomputable def get (t : ValueTree) : ℕ → ℕ × StoredValue :=
  ValueTree.rec (fun v _ => v) (fun _ _ hl hr i =>
    cif Nat.beq (Nat.mod i 2) 0 then force (Nat.div i 2) hl else force (Nat.div i 2) hr) t

/-- `entries` puts the leaves in front of `K`. -/
theorem entries_append (t : ValueTree) : ∀ K, t.entries K = t.entries [] ++ K := by
  induction t with
  | leaf v => exact fun K => rfl
  | node l r hl hr =>
    intro K
    change l.entries (r.entries K) = l.entries (r.entries []) ++ K
    rw [hl, hr K, hl (r.entries []), List.append_assoc]

/-- The leaves of a tree with two parts. -/
theorem mem_entries_node {l r : ValueTree} {x : ℕ × StoredValue} :
    x ∈ (node l r).entries [] ↔ x ∈ l.entries [] ∨ x ∈ r.entries [] := by
  change x ∈ l.entries (r.entries []) ↔ _
  rw [entries_append, List.mem_append]

/-- Each way ends at a leaf of the tree. -/
theorem get_mem (t : ValueTree) : ∀ i, t.get i ∈ t.entries [] := by
  induction t with
  | leaf v => exact fun i => List.mem_singleton.2 rfl
  | node l r hl hr =>
    intro i
    have h : (node l r).get i =
        cif Nat.beq (Nat.mod i 2) 0 then force (Nat.div i 2) l.get else force (Nat.div i 2) r.get :=
      rfl
    rw [h, force_eq, force_eq, mem_entries_node]
    cases Nat.beq (Nat.mod i 2) 0
    · exact .inr (hr _)
    · exact .inl (hl _)

end ValueTree

variable {F : ℕ → Factor} {t : ℕ → Template} {m : ℕ → MomentumChange} {q : ℕ → ZeroSector}

/-- The leaves of the tree have their stored values if the list with the same entries has them. -/
theorem HaveValues.tree {X : List (ℕ × StoredValue)} (h : HaveValues F t m q X) {T : ValueTree}
    (hT : T.entries [] = X) : HaveValues F t m q (T.entries []) := hT ▸ h

/-- Two trees together. -/
theorem HaveValues.node {l r : ValueTree} (hl : HaveValues F t m q (l.entries []))
    (hr : HaveValues F t m q (r.entries [])) :
    HaveValues F t m q ((ValueTree.node l r).entries []) := fun f hf x hx =>
  (ValueTree.mem_entries_node.1 hx).elim (hl f hf x) (hr f hf x)

/-- **From sector to sector.** The labels `Y` that a sector takes from other sectors are leaves of a
tree of labels that have their stored values. The list `I` has the way to each of them. -/
theorem SectorResult.haveValues_tree {X Y : List (ℕ × StoredValue)} (h : SectorResult F t m q X Y)
    {T : ValueTree} (hT : HaveValues F t m q (T.entries [])) (I : List ℕ) (hI : Y = I.map T.get) :
    HaveValues F t m q X := fun l hl => h l hl fun y hy => by
  rw [hI] at hy
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
  exact hT l hl _ (T.get_mem i)

/-- A sector that takes nothing from other sectors. -/
theorem SectorResult.haveValues_of_nil {X : List (ℕ × StoredValue)}
    (h : SectorResult F t m q X []) : HaveValues F t m q X :=
  fun l hl => h l hl fun _ hy => absurd hy List.not_mem_nil

end QED.FourLoop.GroupV.Path

end
