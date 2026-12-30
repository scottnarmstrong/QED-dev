/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.ManyBlocks

/-!
# Checking an elimination in consecutive pieces

An equality of functions of the remaining rows says that a piece can be replaced
by its output row number and store. This statement keeps the whole store, including
the digits that may be used by subsequent operations.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FastB

open QED.Algebra.RatCert.Elim
open QED.Algebra.RatCert.Replay (Relation lazyAnd lazyAnd_eq)
open QED.Algebra.CompactCert (force force_eq)

/-- The elimination of a prefix followed by an arbitrary list of further rows. -/
noncomputable def runner (n M d k : Nat) (T : Store)
    (xs tail : List (Relation × List Nat)) : Bool :=
  runRelations 17 23 n M d (lowPat n.succ) (highPat n.succ) (ones 1 n) (xs ++ tail) k T

/-- The final store of the first piece is the initial store of the second. -/
theorem together {n M d a b c : Nat} {T U V : Store} {xs ys : List (Relation × List Nat)}
    (h : runner n M d a T xs = runner n M d b U [])
    (g : runner n M d b U ys = runner n M d c V []) :
    runner n M d a T (xs ++ ys) = runner n M d c V [] := by
  funext tail
  have h' := (congrFun h (ys ++ tail)).trans (congrFun g tail)
  unfold runner at h' ⊢
  rw [List.append_assoc]
  exact h'

/-- Starting at row zero and finishing at the size of the block gives the test. -/
theorem completed {n M d : Nat} {T : Store} {xs : List (Relation × List Nat)}
    (hn : Nat.ble n 65536 = true)
    (h : runner n M d 0 .nil xs = runner n M d n T []) :
    testRelations 17 23 n M d xs = true := by
  have hr := congrFun h []
  unfold runner at hr
  rw [List.append_nil] at hr
  simp only [testRelations, force_eq, hn, hr]
  exact Nat.beq_refl n

/-- The bound, numbering and elimination of a block suffice before a checked tail. -/
theorem block {N M s : Nat} {b : RelationBlock} {l : List RelationBlock}
    (he : Nat.ble (Nat.add s b.1) N = true)
    (ho : numbersInOrder (Nat.add s b.1) N M b.2 = true)
    (ht : testRelations 17 23 b.1 M (Nat.sub M s) b.2 = true)
    (hr : blocksInOrder 17 23 N M l (Nat.add s b.1) = true) :
    blocksInOrder 17 23 N M (b :: l) s = true := by
  change (force (Nat.add s b.1) fun e => lazyAnd (Nat.ble e N)
    (lazyAnd (numbersInOrder e N M b.2)
      (lazyAnd (testRelations 17 23 b.1 M (Nat.sub M s) b.2)
        (blocksInOrder 17 23 N M l e)))) = true
  rw [force_eq]
  simp only [lazyAnd_eq, he, ho, ht, hr, Bool.and_true]

/-- If the concatenated pieces give the original rows, their test applies to those rows. -/
theorem onRows {n M d : Nat} {T : Store} {xs ys : List (Relation × List Nat)}
    (hn : Nat.ble n 65536 = true)
    (h : runner n M d 0 .nil xs = runner n M d n T []) (e : xs = ys) :
    testRelations 17 23 n M d ys = true :=
  e ▸ completed hn h

end QED.FourLoop.GroupV.Path.FastB
end
