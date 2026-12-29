/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.InsertedRows

/-!
# The tests of stored labels with the names of the stored values

The kernel remembers what it has computed under a hash of the expression, and the hash of a number
depends only on its lowest 64 bits. The functions of a stored value are packed in one number whose
lowest digits are the first column, and many labels have the same first column. The tests below are
`checkStoredShape` and `checkStoredInGroup` with the constant `V` in place of its number, so that the
expressions of different labels are different for the hash as well. They are equal to the old tests
by computation.

* `checkNamedShape_eq`, `checkNamedInGroup_eq`: the equalities.
* `every_of_namedShape`, `groups_of_named`: the same for the lists of `InsertionTest`.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path

open QED.Algebra.RatCert.Replay

noncomputable section

/-- `lanesMatch` with the name of the stored value. -/
def lanesMatchNamed (V : StoredValue) (y : ℕ) (l : StoredLanes) (i : ℕ) : Bool :=
  StoredLanes.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun d p _ _ f _ ih i =>
    lazyAnd (checkFunction V.x y p (Nat.add i d) f) (ih (Nat.add i d))) l i

/-- `checkStoredShape` with the name of the stored value. -/
def checkNamedShape (G : ℕ) (T : ℕ → ℕ) (t : StoredLabel) : Bool :=
  StoredLabel.rec (fun L V l =>
    lazyAnd (lazyAnd (storedGroupsSorted G l (nat_lit 0)) (Nat.beq (storedGroupSet l)
      (labelGroups L))) (lazyAnd (checkBlocks V.B) <| lazyAnd (smallPowers V.n V.x) <|
    lazyAnd (StoredGroups.rec true (fun g _ p m _ s => lazyAnd (lazyAnd
      (lazyAnd (lanesMatchNamed V (T g) p (nat_lit 0)) (lanesMatchNamed V (T g) m (nat_lit 0)))
      (lazyAnd (lazyAnd (lanesSorted p) (lanesSorted m))
        (Nat.beq (Nat.land (laneSet p) (laneSet m)) (nat_lit 0)))) s) l)
    (lazyAnd (Nat.beq (StoredGroups.rec (nat_lit 0) (fun _ _ p m _ s =>
      lanesCount p (lanesCount m s)) l) V.n)
      (Nat.beq (Nat.succ (StoredGroups.rec (nat_lit 0) (fun _ _ p m _ s =>
        lanesFunctionSet p (lanesFunctionSet m s)) l)) (twoPow V.n))))) t

/-- `firstRow` with the name of the stored value. -/
def firstRowNamed (V : StoredValue) (p : ℕ) : ℕ := shortField V.x p (nat_lit 464)

/-- `rowCount` with the name of the stored value. -/
def rowCountNamed (V : StoredValue) (p : ℕ) : ℕ := shortField V.x p (nat_lit 480)

/-- `functionInside` with the name of the stored value. -/
def functionInsideNamed (V : StoredValue) (p : ℕ) (S : DigitBlock) (r : ℕ) : Bool :=
  withBlock V.B (shortField V.x p (nat_lit 448)) (fun b => lazyAnd (blockInside S r b)
    (DigitBlock.rec (fun _ _ _ l2 _ =>
      Nat.ble (Nat.add (firstRowNamed V p) (rowCountNamed V p)) (twoPow l2)) b)) false

/-- `lanesValue` with the name of the stored value. -/
def lanesValueNamed (V : StoredValue) (c : DigitClass) (C : ℕ) (b : Bool) (l : StoredLanes) : ℕ :=
  StoredLanes.rec (nat_lit 0) (fun d p S r f _ s =>
    Nat.shiftLeft (Nat.add (Nat.mul (signedDifference b
      (blockDigits c S (Nat.add r (firstRowNamed V p)) (rowCountNamed V p))
      (blockDigitsBias c S (rowCountNamed V p))) (cofactorValue f)) s) (Nat.mul C d)) l

/-- `lanesBounded` with the name of the stored value. -/
def lanesBoundedNamed (F : ℕ → Factor) (V : StoredValue) (c : DigitClass) (G : ℕ) (b : Bool)
    (l : StoredLanes) : Bool :=
  StoredLanes.rec true (fun _ p S r f _ s => lazyAnd (lazyAnd (functionInsideNamed V p S r)
    (lazyAnd (Bool.rec
      (Nat.ble (blockDigits c S (Nat.add r (firstRowNamed V p)) (rowCountNamed V p))
        (blockDigitsBias c S (rowCountNamed V p)))
      (Nat.ble (blockDigitsBias c S (rowCountNamed V p))
        (blockDigits c S (Nat.add r (firstRowNamed V p)) (rowCountNamed V p))) b)
      (lazyAnd (checkCofactor F c f) (boundsLe G (Nat.add (blockDigitsBounds S (rowCountNamed V p))
        (cofactorBounds F f)))))) s) l

/-- `checkStoredInGroup` with the name of the stored value. -/
def checkNamedInGroup (F : ℕ → Factor) (P : ℕ → PackParams) (g : ℕ) (t : StoredLabel) : Bool :=
  StoredLabel.rec (fun L V l => lazyAnd (smallLabelFast (P g) g L) <|
    StoredGroups.rec true (fun g' c p n _ s => Bool.rec s (lazyAnd (lazyAnd (checkClass (P g) c)
      (lazyAnd (lazyAnd (Nat.ble (Nat.succ (lanesEnd p)) (P g).ts)
        (Nat.ble (Nat.succ (lanesEnd n)) (P g).ts))
      (lazyAnd (lazyAnd (lanesBoundedNamed F V c (storedLimits (P g)) true p)
        (lanesBoundedNamed F V c (storedLimits (P g)) false n))
      (Nat.beq (Nat.add (lanesValueNamed V c (C (P g)) true p)
          (withGroupValueFast L g false (fun v => v) (nat_lit 0)))
        (Nat.add (lanesValueNamed V c (C (P g)) false n)
          (withGroupValueFast L g true (fun v => v) (nat_lit 0))))))) s) (Nat.beq g' g)) l) t

/-- The test with names is the test of the form. -/
theorem checkNamedShape_eq (G : ℕ) (T : ℕ → ℕ) : checkNamedShape G T = checkStoredShape G T := rfl

/-- The test with names is the test in a group. -/
theorem checkNamedInGroup_eq (F : ℕ → Factor) (P : ℕ → PackParams) (g : ℕ) :
    checkNamedInGroup F P g = checkStoredInGroup F P g := rfl

/-- The form of the stored labels, from the test with names. -/
theorem every_of_namedShape {G : ℕ} {T : ℕ → ℕ} {S : List (List StoredLabel)}
    (h : every (checkNamedShape G T) S = true) : every (checkStoredShape G T) S = true := h

/-- Two tests that hold. -/
theorem lazyAnd_of {a b : Bool} (ha : a = true) (hb : b = true) : lazyAnd a b = true := by
  rw [lazyAnd_eq, ha, hb, Bool.and_true]

/-- A test holds for all lists that are in `S`, one after the other. -/
inductive EveryPart {α : Type} (f : α → Bool) : List (List α) → Prop
  | nil : EveryPart f []
  | cons {l : List α} {S : List (List α)} (h : every f [l] = true) (t : EveryPart f S) :
    EveryPart f (l :: S)

/-- A test for a list of lists, from the tests for each list. -/
theorem every_of_parts {α : Type} {f : α → Bool} {S : List (List α)} (h : EveryPart f S) :
    every f S = true := by
  induction h with
  | nil => rfl
  | @cons l S h _ ih =>
    have h1 : lazyAnd (List.rec true (fun x _ t => lazyAnd (f x) t) l) true = true := h
    rw [lazyAnd_eq, Bool.and_eq_true] at h1
    exact lazyAnd_of h1.1 ih

/-- The stored labels and the rows in a group, from the test with names. -/
theorem groups_of_named {F F₂ : ℕ → Factor} {p : ℕ → PackParams} {g : ℕ}
    {S : List (List StoredLabel)} {rows : List (List InsertedRow)}
    (h : lazyAnd (every (checkNamedInGroup F p g) S) (every (checkInsertedRow F F₂ p g) rows)
      = true) :
    lazyAnd (every (checkStoredInGroup F p g) S) (every (checkInsertedRow F F₂ p g) rows)
      = true := h

end

end QED.FourLoop.GroupV.Path

end
