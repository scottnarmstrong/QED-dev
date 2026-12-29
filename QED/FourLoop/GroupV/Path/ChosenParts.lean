/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.ChosenEntries

/-!
# The test of a group in several theorems

The test `chosenInGroup` of a group with many long numbers needs much memory when it is one theorem.
Here the labels of the group are counted in one or several theorems, one for each half of their tree
or for each half of a half, and the rows are tested in other theorems, each for some of the rows.

* `countIn_node`: the labels in the two halves of a tree are the labels of the tree.
* `rowsIn_append`: the rows of the two parts of a list are the rows of the list.
* `chosenInGroup_of_parts`: the labels and the rows of a group together.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path

open QED.Algebra.RatCert
open QED.Algebra.RatCert.Replay

noncomputable section

/-- The tree has two halves. -/
def ItemTree.isNode {α : Type} (T : ItemTree α) : Bool :=
  ItemTree.rec (fun _ => false) (fun _ _ _ _ => true) T

/-- The left half of a tree; a single item stays. -/
def ItemTree.fst {α : Type} (T : ItemTree α) : ItemTree α :=
  ItemTree.rec (fun a => .leaf a) (fun l _ _ _ => l) T

/-- The right half of a tree; a single item stays. -/
def ItemTree.snd {α : Type} (T : ItemTree α) : ItemTree α :=
  ItemTree.rec (fun a => .leaf a) (fun _ r _ _ => r) T

/-- The choice in the left half. -/
def Choice.fst (c : Choice) : Choice :=
  Choice.rec .none .all (fun c _ => c) (fun _ _ => .none) (fun a _ _ _ => a) c

/-- The choice in the right half. -/
def Choice.snd (c : Choice) : Choice :=
  Choice.rec .none .all (fun _ _ => .none) (fun c _ => c) (fun _ b _ _ => b) c

/-- Exactly `n` of the chosen labels of a tree have an entry in the group `g` and pass the test
there. -/
def countIn (F : ℕ → Factor) (p : ℕ → PackParams) (g : ℕ) (S : ItemTree StoredLabel) (c : Choice)
    (n : ℕ) : Bool :=
  Nat.beq (chosenSum (labelPasses F p g) S c) n

/-- The rows of a list pass their tests in the group `g`, and exactly `n` of their chosen
coefficients have an entry there. -/
def rowsIn (F F₂ : ℕ → Factor) (p : ℕ → PackParams) (g : ℕ) (R : List ChosenRow) (n : ℕ) : Bool :=
  lazyAnd (Nat.beq (chosenTerms g R) n)
    (List.rec true (fun R _ s => lazyAnd (lazyAnd (checkNamedInGroup F p g R.row.sum)
      (chosenRowHolds F₂ (p g) g R)) s) R)

/-- Nothing is chosen. -/
private theorem chosenSum_none {α : Type} (f : α → ℕ) (T : ItemTree α) :
    chosenSum f T .none = 0 := by
  cases T <;> rfl

/-- **The labels in the two halves of a tree are the labels of the tree.** -/
theorem countIn_node {F : ℕ → Factor} {p : ℕ → PackParams} {g : ℕ} {S : ItemTree StoredLabel}
    {c : Choice} {a b : ℕ} (h : S.isNode = true) (ha : countIn F p g S.fst c.fst a = true)
    (hb : countIn F p g S.snd c.snd b = true) : countIn F p g S c (Nat.add a b) = true := by
  replace ha := Nat.eq_of_beq_eq_true ha
  replace hb := Nat.eq_of_beq_eq_true hb
  cases S with
  | leaf s => exact (Bool.false_ne_true h).elim
  | node l r =>
    subst ha hb
    refine Nat.beq_eq.mpr ?_
    cases c with
    | none => exact (congrArg₂ Nat.add (chosenSum_none _ l) (chosenSum_none _ r)).symm
    | all => rfl
    | left c => exact (congrArg (Nat.add _) (chosenSum_none _ r)).symm
    | right c =>
      exact ((congrArg (fun x => Nat.add x _) (chosenSum_none _ l)).trans (Nat.zero_add _)).symm
    | both a b => rfl

/-- **The rows of the two parts of a list are the rows of the list.** -/
theorem rowsIn_append {F F₂ : ℕ → Factor} {p : ℕ → PackParams} {g : ℕ} {R : List ChosenRow}
    (k : ℕ) {a b : ℕ} (ha : rowsIn F F₂ p g (R.take k) a = true)
    (hb : rowsIn F F₂ p g (R.drop k) b = true) : rowsIn F F₂ p g R (Nat.add a b) = true := by
  rw [rowsIn, lazyAnd_eq, Bool.and_eq_true] at ha hb
  obtain ⟨ha, ha'⟩ := ha
  obtain ⟨hb, hb'⟩ := hb
  replace ha := Nat.eq_of_beq_eq_true ha
  replace hb := Nat.eq_of_beq_eq_true hb
  subst ha hb
  suffices h : ∀ L M : List ChosenRow,
      Nat.add (chosenTerms g L) (chosenTerms g M) = chosenTerms g (L ++ M) ∧
      (List.rec true (fun R _ s => lazyAnd (lazyAnd (checkNamedInGroup F p g R.row.sum)
        (chosenRowHolds F₂ (p g) g R)) s) L = true →
      List.rec true (fun R _ s => lazyAnd (lazyAnd (checkNamedInGroup F p g R.row.sum)
        (chosenRowHolds F₂ (p g) g R)) s) M = true →
      List.rec true (fun R _ s => lazyAnd (lazyAnd (checkNamedInGroup F p g R.row.sum)
        (chosenRowHolds F₂ (p g) g R)) s) (L ++ M) = true) by
    have h1 := h (R.take k) (R.drop k)
    rw [List.take_append_drop] at h1
    rw [rowsIn]
    exact lazyAnd_of (Nat.beq_eq.mpr h1.1.symm) (h1.2 ha' hb')
  intro L M
  induction L with
  | nil => exact ⟨Nat.zero_add _, fun _ h => h⟩
  | cons r L ih =>
    refine ⟨?_, fun h1 h2 => ?_⟩
    · exact (Nat.add_assoc _ _ _).trans (congrArg (Nat.add _) ih.1)
    · replace h1 : lazyAnd (lazyAnd (checkNamedInGroup F p g r.row.sum)
        (chosenRowHolds F₂ (p g) g r)) (List.rec true _ L) = true := h1
      rw [lazyAnd_eq, Bool.and_eq_true] at h1
      exact lazyAnd_of h1.1 (ih.2 h1.2 h2)

/-- **The test of a group** from the counts of its labels and of the coefficients in its rows. -/
theorem chosenInGroup_of_parts {F F₂ : ℕ → Factor} {p : ℕ → PackParams} {S : ItemTree StoredLabel}
    {choice : ℕ → Choice} {R : List ChosenRow} {N : ℕ → ℕ} {g m n : ℕ}
    (h : countIn F p g S (choice g) m = true) (hR : rowsIn F F₂ p g R n = true)
    (hN : Nat.beq (Nat.add m n) (N g) = true) : chosenInGroup F F₂ p S choice R N g = true := by
  rw [rowsIn, lazyAnd_eq, Bool.and_eq_true] at hR
  obtain ⟨h1, h2⟩ := hR
  replace h := Nat.eq_of_beq_eq_true h
  replace h1 := Nat.eq_of_beq_eq_true h1
  subst h h1
  exact lazyAnd_of hN h2

end

end QED.FourLoop.GroupV.Path

end
