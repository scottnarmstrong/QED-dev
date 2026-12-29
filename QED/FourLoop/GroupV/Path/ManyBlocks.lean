/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.EliminationTest

/-!
# The order of the labels in a sector with many blocks

`sectorInOrder` has a nested case distinction for each block. For a sector with about a thousand
blocks this is too deep for the kernel. `blocksInOrder` is the same test, written so that the kernel
goes from block to block without nesting.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path

open QED.Algebra.RatCert.Elim (testRelations)
open QED.Algebra.RatCert.Replay (lazyAnd lazyAnd_eq)
open QED.Algebra.CompactCert (force force_eq rec_eq)

/-- The test of the order of the labels and of all eliminations, block after block. -/
noncomputable def blocksInOrder (a b N M : ℕ) (l : List RelationBlock) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun s => Nat.beq s N) (fun B _ ih s =>
    force (Nat.add s B.1) fun e => lazyAnd (Nat.ble e N) (lazyAnd (numbersInOrder e N M B.2)
      (lazyAnd (testRelations a b B.1 M (Nat.sub M s) B.2) (ih e)))) l

/-- The two tests agree. -/
theorem sectorInOrder_eq (a b N M : ℕ) : ∀ (l : List RelationBlock) (s : ℕ),
    sectorInOrder a b N M l s = blocksInOrder a b N M l s
  | [], _ => rfl
  | B :: l, s => by
    have h1 : blocksInOrder a b N M (B :: l) s = force (Nat.add s B.1) fun e =>
      lazyAnd (Nat.ble e N) (lazyAnd (numbersInOrder e N M B.2)
        (lazyAnd (testRelations a b B.1 M (Nat.sub M s) B.2) (blocksInOrder a b N M l e))) := rfl
    have h2 : sectorInOrder a b N M (B :: l) s = cif Nat.ble (Nat.add s B.1) N then
      cif numbersInOrder (Nat.add s B.1) N M B.2 then
        cif testRelations a b B.1 M (Nat.sub M s) B.2 then sectorInOrder a b N M l (Nat.add s B.1)
        else false else false else false := rfl
    rw [h1, h2, force_eq, sectorInOrder_eq a b N M l]
    simp only [rec_eq, lazyAnd_eq]
    cases Nat.ble (Nat.add s B.1) N <;> cases numbersInOrder (Nat.add s B.1) N M B.2 <;>
      cases testRelations a b B.1 M (Nat.sub M s) B.2 <;> simp

end QED.FourLoop.GroupV.Path

end
