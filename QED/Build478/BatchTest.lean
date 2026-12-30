/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.SectorTest

/-!
# Checking consecutive parts of a sector separately

A test can be applied to each part independently. In the arithmetic test the list of
active groups of a relation is read as a bit mask. A positive result still requires
the two sides to agree in every listed group and the numbers to fit their boxes.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FastB

open QED.Algebra.RatCert.Replay

noncomputable section

/-- Run a Boolean test on each entry in a part. -/
def partTest {α : Type} (f : α → Bool) (xs : List α) : Bool :=
  List.rec true (fun x _ s => lazyAnd (f x) s) xs

/-- The test on an empty list of parts succeeds. -/
theorem empty {α : Type} {f : α → Bool} : every f [] = true := rfl

/-- An accepted part before an accepted tail gives an accepted list. -/
theorem more {α : Type} {f : α → Bool} {x : List α} {xs : List (List α)}
    (hx : partTest f x = true) (hs : every f xs = true) :
    every f (x :: xs) = true := by
  change lazyAnd (partTest f x) (every f xs) = true
  rw [hx, hs]
  rfl

/-- Two accepted lists of parts give an accepted concatenation. -/
theorem joined {α : Type} {f : α → Bool} {xs ys : List (List α)}
    (hx : every f xs = true) (hy : every f ys = true) :
    every f (xs ++ ys) = true := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    change lazyAnd (partTest f x) (every f xs) = true at hx
    cases h : partTest f x with
    | false => rw [h] at hx; contradiction
    | true =>
      rw [h] at hx
      exact more h (ih hx)

/-- The two accepted tests give an accepted conjunction. -/
theorem both {a b : Bool} (ha : a = true) (hb : b = true) : lazyAnd a b = true := by
  rw [ha, hb]
  rfl

/-- A group number occurs in a bit mask. -/
def present (x g : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight x g) (nat_lit 1)) (nat_lit 1)

/-- In a listed group the magnitudes fit and the two sides coincide. -/
def equation (P : Nat → PackParams) (g : Nat) (r : Relation) : Bool :=
  Relation.rec (fun p n l => Bool.rec true
    (lazyAnd (smallTermsFast (P g) g p) (lazyAnd (smallTermsFast (P g) g n)
      (Nat.beq (relationSideFast (P g) p n g) (relationSideFast (P g) n p g))))
    (present (listedGroups l) g)) r

end

end QED.FourLoop.GroupV.Path.FastB

end
