/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.FastTree

/-! # A signed product discarding unused high bits of the left operand -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.FastMatrix.ChopLT

noncomputable section

/-- A tag encodes twice the binary shift plus the sign bit. -/
def times (m mask s x t y : Nat) : Nat :=
  let shift := Nat.add (Nat.shiftRight s 1) (Nat.shiftRight t 1)
  let low := Nat.land x (Nat.shiftRight mask shift)
  let value := Nat.shiftLeft (Nat.mul low y) shift
  Bool.rec (Nat.sub m (Nat.land value mask)) value
    (Nat.beq (Nat.land s 1) (Nat.land t 1))

/-- Empty branches contribute zero. Signs and shifts are applied to the products. -/
def sum (m mask : Nat) (a : Tree) : Tree → Nat :=
  Tree.rec (motive := fun _ => Tree → Nat) (fun _ => 0)
    (fun s x b => Tree.rec 0 (fun t y => times m mask s x t y) (fun _ _ _ _ => 0) b)
    (fun _ _ l r b => Tree.rec 0 (fun _ _ => 0)
      (fun u v _ _ => Nat.add (l u) (r v)) b) a

/-- Check a column of the signed product. -/
def check (a : Tree) (c : Column) : Bool :=
  Column.rec (fun bits b y =>
    let m := Nat.shiftLeft 1 bits
    let mask := Nat.sub m 1
    Nat.beq (Nat.land (sum m mask a b) mask) y) c

/-- Check all columns of one block. -/
def run (a : Tree) (cs : List Column) : Bool :=
  List.rec true (fun c _ v => check a c && v) cs

def Good (a : Tree) (cs : List Column) : Prop := run a cs = true

def Bad (a : Tree) (cs : List Column) : Prop := run a cs = false

end

end QED.FourLoop.GroupV.Path.FormC.FastMatrix.ChopLT

end
