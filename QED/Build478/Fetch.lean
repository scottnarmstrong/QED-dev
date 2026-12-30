/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.Bench

/-! # Input positions and packed products on a shared grid -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.Trace.FastC

noncomputable section

def after {α : Type} (xs : List α) (i : Nat) : List α :=
  Nat.rec xs (fun _ ys => List.rec [] (fun _ ts _ => ts) ys) i

def fetch {α : Type} (zero : α) (xs : List α) (i : Nat) : α :=
  List.rec zero (fun t _ _ => t) (after xs i)

structure Box where
  col : Nat
  data : Nat

structure Source where
  start : Nat
  upper : Num
  cells : List Box

def noneSrc : Source := ⟨0, .one, []⟩

def locate (xs : List Source) (i : Nat) := fetch noneSrc xs i

def locateY (xs : List Source) (i j : Nat) :=
  fetch (Box.mk 0 0) (locate xs i).cells j

inductive Picks where
  | stop
  | pick (i j : Nat) (more : Picks)

def checkCol (xs : List Source) (k : Nat) (ps : Picks) : Bool :=
  Picks.rec true (fun i j _ r => (Nat.beq (locateY xs i j).col k) && r) ps

def cover (xs : List Source) (ps : Picks) : Nat :=
  Picks.rec 0 (fun i j _ r =>
    Nat.add (Nat.shiftLeft 1 (Nat.add (locate xs i).start j)) r) ps

def products (xs : List Source) (g : Grid) (ps : Picks) : Nat :=
  Picks.rec 0 (fun i j _ r =>
    Nat.add (Nat.mul (residue g (locate xs i).upper) (locateY xs i j).data) r) ps

def result (xs : List Source) (g : Grid) (ps : Picks) (v : Num) : Bool :=
  Nat.beq (g.low (products xs g ps)) (residue g v)

end

end QED.FourLoop.GroupV.Path.FormC.Trace.FastC

end
