/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

/-! # Sparse products of signed residues with power-of-two factors -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.FastMatrix

/-- A tip has key one. The two subtrees use twice the key and twice the key plus one. -/
inductive Tree where
  | empty
  | tip (tag x : Nat)
  | fork (a b : Tree)

noncomputable section

/-- At a tip, the right tag stores twice a bit shift plus the sign bit. -/
def mul (m mask a tag b : Nat) : Nat :=
  let u := Nat.land (Nat.shiftLeft a (Nat.shiftRight tag 1)) mask
  Nat.mul (Bool.rec (Nat.sub m u) u (Nat.beq (Nat.land tag 1) 0)) b

/-- Descend only when both trees branch. An unmatched subtree contributes zero. -/
def dot (m mask : Nat) (a : Tree) : Tree → Nat :=
  Tree.rec (motive := fun _ => Tree → Nat) (fun _ => 0)
    (fun _ x b => Tree.rec 0 (fun t y => mul m mask x t y) (fun _ _ _ _ => 0) b)
    (fun _ _ l r b => Tree.rec 0 (fun _ _ => 0)
      (fun u v _ _ => Nat.add (l u) (r v)) b) a

/-- The target is a residue for the selected depth. -/
structure Column where
  bits : Nat
  tree : Tree
  target : Nat

/-- Compare a dot product and its target modulo the indicated power of two. -/
def check (a : Tree) (c : Column) : Bool :=
  Column.rec (fun bits b y =>
    let m := Nat.shiftLeft 1 bits
    let mask := Nat.sub m 1
    Nat.beq (Nat.land (dot m mask a b) mask) y) c

/-- Compare all columns in a block. -/
def run (a : Tree) (cs : List Column) : Bool :=
  List.rec true (fun c _ v => check a c && v) cs

def Good (a : Tree) (cs : List Column) : Prop := run a cs = true

def Bad (a : Tree) (cs : List Column) : Prop := run a cs = false

theorem good : true = true := rfl

theorem bad : false = false := rfl

end

end QED.FourLoop.GroupV.Path.FormC.FastMatrix

end
