/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.RunB

/-!
# Checking consecutive prefixes of the elimination blocks
-/

@[expose] public section
namespace QED.FourLoop.GroupV.Path.FastB

open QED.Algebra.RatCert.Elim
open QED.Algebra.RatCert.Replay (lazyAnd lazyAnd_eq)
open QED.Algebra.CompactCert (force force_eq)

/-- Return the ending row number if the given sequence of blocks passes. -/
noncomputable def blocksPrefix (N M : Nat) (bs : List RelationBlock) : Nat → Option Nat :=
  List.rec (motive := fun _ => Nat → Option Nat) some (fun b _ next start =>
    force (start + b.1) fun stop =>
      if Nat.ble stop N && numbersInOrder stop N M b.2 &&
          testRelations 17 23 b.1 M (M - start) b.2 then next stop else none) bs

/-- A single block passes the prefix test if its three component tests pass. -/
theorem prefix_single {N M start stop : Nat} {b : RelationBlock}
    (hstop : start + b.1 = stop)
    (hbound : Nat.ble stop N = true) (horder : numbersInOrder stop N M b.2 = true)
    (htest : testRelations 17 23 b.1 M (M - start) b.2 = true) :
    blocksPrefix N M [b] start = some stop := by
  simp [blocksPrefix, force_eq, hstop, Nat.le_of_ble_eq_true hbound, horder, htest]

/-- A checked prefix followed by checked further blocks passes the order and elimination test. -/
theorem prefix_then {N M start stop : Nat} {xs ys : List RelationBlock}
    (hp : blocksPrefix N M xs start = some stop)
    (ht : blocksInOrder 17 23 N M ys stop = true) :
    blocksInOrder 17 23 N M (xs ++ ys) start = true := by
  induction xs generalizing start with
  | nil =>
    have h : start = stop := Option.some.inj hp
    simpa [h] using ht
  | cons b bs ih =>
    have hp' : (if Nat.ble (start + b.1) N && numbersInOrder (start + b.1) N M b.2 &&
        testRelations 17 23 b.1 M (M - start) b.2 then
      blocksPrefix N M bs (start + b.1) else none) = some stop := by
      simpa only [blocksPrefix, force_eq] using hp
    split at hp'
    · rename_i h
      obtain ⟨h, htest⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨hb, ho⟩ := Bool.and_eq_true_iff.mp h
      exact block hb ho htest (ih hp')
    · contradiction

end QED.FourLoop.GroupV.Path.FastB
end
