/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.NamedValues

/-!
# Rows with inserted values: only the entries of a group are visited

In a group of lanes most labels of a large file have no value, so their coefficients do not count
there. The tests of this file visit in each group only the labels and the coefficients that have an
entry. Data of the file say which ones these are, as a path through a balanced tree, so no item can
be visited twice. Nothing has to be known about these data: each test counts the entries that it has
visited, and the sum of these numbers over all groups must be the number of all entries.

* `ItemTree`, `Choice`, `chosenSum`: a sum over the chosen items of a tree.
* `chosenInGroup`: the test of the labels and rows of a file in one group.
* `allEntries`: the number of all entries.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path

open QED.Algebra.RatCert
open QED.Algebra.RatCert.Replay

noncomputable section

/-! ### Sums over chosen items -/

/-- A list as a tree. -/
inductive ItemTree (α : Type) where
  | leaf (a : α)
  | node (l r : ItemTree α)

/-- The items of a tree from the left to the right, in front of a list. -/
def ItemTree.toList {α : Type} (T : ItemTree α) : List α → List α :=
  ItemTree.rec (motive := fun _ => List α → List α) (fun a k => a :: k)
    (fun _ _ l r k => l (r k)) T

/-- Which items of a tree are visited: none, all, or a choice in one of the two halves or in both.
-/
inductive Choice where
  | none
  | all
  | left (c : Choice)
  | right (c : Choice)
  | both (l r : Choice)

/-- The sum of `f` over the chosen items of a tree. -/
def chosenSum {α : Type} (f : α → ℕ) (T : ItemTree α) : Choice → ℕ :=
  ItemTree.rec (motive := fun _ => Choice → ℕ)
    (fun a c => Choice.rec 0 (f a) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ _ _ => 0) c)
    (fun _ _ l r c => Choice.rec 0 (Nat.add (l .all) (r .all)) (fun c _ => l c) (fun c _ => r c)
      (fun a b _ _ => Nat.add (l a) (r b)) c) T

/-! ### The entries of the labels -/

/-- The label has an entry in the group `g`. -/
def occursIn (g : ℕ) (L : Label) : Bool :=
  GroupValues.rec false (fun _ _ _ _ _ _ => true) (labelFromGroup g L)

/-- The number of the entries of a label. -/
def numberOfEntries (L : Label) : ℕ :=
  Label.rec (fun _ _ vs => GroupValues.rec 0 (fun _ _ _ _ _ s => Nat.succ s) vs) L

/-- `1` for a stored label that has an entry in the group `g` and passes the test there. -/
def labelPasses (F : ℕ → Factor) (p : ℕ → PackParams) (g : ℕ) (s : StoredLabel) : ℕ :=
  cif lazyAnd (occursIn g s.L) (checkNamedInGroup F p g s) then 1 else 0

/-! ### The coefficients of a row -/

/-- The coefficients of a row: a record, a label and the number of its function. -/
def rowTerms (parts : List (StoredValue × List Label)) : List (StoredValue × Label × ℕ) :=
  parts.flatMap fun q => (q.2.zipIdx 0).map fun u => (q.1, u)

/-- A row with its coefficients in a tree, and the choice of the coefficients in each group. -/
structure ChosenRow where
  /-- The row. -/
  row : InsertedRow
  /-- The coefficients. -/
  terms : ItemTree (StoredValue × Label × ℕ)
  /-- The coefficients that are visited in each group. -/
  choice : ℕ → Choice

/-- `1` for a coefficient whose label has an entry in the group `g`. -/
def termOccurs (g : ℕ) (u : StoredValue × Label × ℕ) : ℕ :=
  cif occursIn g u.2.1 then 1 else 0

/-- The product of a coefficient with the value of its label in the group `g`, if it has the sign
`s`, else `0`. -/
def termProduct (c : DigitClass) (g : ℕ) (s : Bool) (u : StoredValue × Label × ℕ) : ℕ :=
  Prod.rec (fun V v => Prod.rec (fun L a =>
    cif Nat.ble (numeratorBias c V a) (numeratorDigits c V a) then
      productFast L g s (Nat.sub (numeratorDigits c V a) (numeratorBias c V a)) 0
    else productFast L g (Bool.not s) (Nat.sub (numeratorBias c V a) (numeratorDigits c V a)) 0) v)
    u

/-- `insertionHolds` with the sums over the chosen coefficients. -/
def chosenRowHolds (F : ℕ → Factor) (P : PackParams) (g : ℕ) (R : ChosenRow) : Bool :=
  lazyAnd (lazyAnd (lazyAnd (checkClass P (R.row.cls g)) (Nat.ble R.row.bits P.w))
    (lazyAnd (Nat.ble R.row.lengthZ P.nz)
      (lazyAnd (Nat.ble (Nat.add P.zm (Nat.pred R.row.lengthZ)) P.nz)
        (Nat.ble (Nat.add P.em (Nat.pred R.row.lengthE)) P.nh)))) <|
  lazyAnd (factorFits F P (R.row.cls g) R.row (R.row.factor g)) (Nat.beq
    (Nat.add (chosenSum (termProduct (R.row.cls g) g true) R.terms (R.choice g))
      (productFast R.row.sum.L g false (cofactorValue (R.row.factor g)) 0))
    (Nat.add (chosenSum (termProduct (R.row.cls g) g false) R.terms (R.choice g))
      (productFast R.row.sum.L g true (cofactorValue (R.row.factor g)) 0)))

/-! ### The test of a file -/

/-- The number of the visited coefficients whose label has an entry in the group `g`. -/
def chosenTerms (g : ℕ) (R : List ChosenRow) : ℕ :=
  List.rec 0 (fun R _ s => Nat.add (chosenSum (termOccurs g) R.terms (R.choice g)) s) R

/-- **The test of the labels and the rows of a file in the group `g`.** Only the chosen labels and
coefficients are visited; `N g` of them have an entry in this group, and these labels pass. -/
def chosenInGroup (F F₂ : ℕ → Factor) (p : ℕ → PackParams) (S : ItemTree StoredLabel)
    (choice : ℕ → Choice) (R : List ChosenRow) (N : ℕ → ℕ) (g : ℕ) : Bool :=
  lazyAnd (Nat.beq (Nat.add (chosenSum (labelPasses F p g) S (choice g)) (chosenTerms g R)) (N g))
    (List.rec true (fun R _ s => lazyAnd (lazyAnd (checkNamedInGroup F p g R.row.sum)
      (chosenRowHolds F₂ (p g) g R)) s) R)

/-- The number of all entries of the labels and of the coefficients, in all groups. -/
def allEntries (S : ItemTree StoredLabel) (R : List ChosenRow) : ℕ :=
  Nat.add (chosenSum (fun s => numberOfEntries s.L) S .all)
    (List.rec 0 (fun R _ s =>
      Nat.add (chosenSum (fun u => numberOfEntries u.2.1) R.terms .all) s) R)

/-- The sum of the first `G` values. -/
def firstSum (N : ℕ → ℕ) (G : ℕ) : ℕ := Nat.rec 0 (fun g s => Nat.add (N g) s) G

/-- **The entries of all groups are those of a file**, one test for all groups: the trees have the
labels and the coefficients of the file, and the numbers of the visited entries add up to all. -/
structure ChosenTest (G : ℕ) (S : List (List StoredLabel)) (rows : List (List InsertedRow))
    (tree : ItemTree StoredLabel) (R : List ChosenRow) (N : ℕ → ℕ) : Prop where
  /-- The labels of the tree. -/
  labels : tree.toList [] = S.flatten
  /-- The rows. -/
  rows : R.map ChosenRow.row = rows.flatten
  /-- The coefficients of the rows. -/
  terms : (R.map fun r => r.terms.toList []) = R.map fun r => rowTerms r.row.parts
  /-- No entry is left out. -/
  count : Nat.beq (firstSum N G) (allEntries tree R) = true

end

end QED.FourLoop.GroupV.Path

end
