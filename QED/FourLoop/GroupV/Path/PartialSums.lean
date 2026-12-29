/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.CutParts

/-!
# The test of a long row from partial sums

The test of a row in a group of columns is one equality of numbers: the sum of the coefficients
times the values of the labels is a multiple of the stored row. For a row with thousands of
coefficients this needs much memory in one theorem. Here the coefficients are divided into the
halves of their tree, or into halves of halves. For each part two stored numbers `X` and `Y` say
that the products with positive sign minus the products with negative sign are `X - Y`. No
coefficient can be left out or taken twice, because the parts are the two halves of the same tree.

* `partialSum_node`: the partial sums of the two halves of a tree add up to that of the tree.
* `rowsInCut_of_partialSum`: the test of a row from its partial sum and `rowRest`, which has all of
  the test except the products of the coefficients.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path

open QED.Algebra.RatCert
open QED.Algebra.RatCert.Replay

noncomputable section

/-- The products of the chosen coefficients with positive sign minus those with negative sign are
`X - Y`, as an equality of natural numbers. -/
def partialSum (c : DigitClass) (g : ℕ) (T : ItemTree (StoredValue × Label × ℕ)) (ch : Choice)
    (X Y : ℕ) : Bool :=
  Nat.beq (Nat.add (chosenSum (termProductCut c g true) T ch) Y)
    (Nat.add (chosenSum (termProductCut c g false) T ch) X)

/-- The test of the row `R` in the group `g` without the products of its coefficients, whose sum is
`X - Y`: exactly `n` chosen coefficients have an entry in the group, the stored row passes its test,
the row and its factor keep the limits, and `X - Y` is the factor times the stored row. -/
def rowRest (F F₂ : ℕ → Factor) (p : ℕ → PackParams) (g : ℕ) (R : ChosenRow) (n X Y : ℕ) : Bool :=
  lazyAnd (Nat.beq (chosenSum (termOccurs g) R.terms (R.choice g)) n) <|
  lazyAnd (checkCutInGroup F p g R.row.sum) <|
  lazyAnd (lazyAnd (lazyAnd (checkClass (p g) (R.row.cls g)) (Nat.ble R.row.bits (p g).w))
    (lazyAnd (Nat.ble R.row.lengthZ (p g).nz)
      (lazyAnd (Nat.ble (Nat.add (p g).zm (Nat.pred R.row.lengthZ)) (p g).nz)
        (Nat.ble (Nat.add (p g).em (Nat.pred R.row.lengthE)) (p g).nh)))) <|
  lazyAnd (factorFits F₂ (p g) (R.row.cls g) R.row (R.row.factor g)) <|
  Nat.beq (Nat.add X (productFast R.row.sum.L g false (cofactorValue (R.row.factor g)) 0))
    (Nat.add Y (productFast R.row.sum.L g true (cofactorValue (R.row.factor g)) 0))

/-- The sum over the chosen items is the sum over the two halves of a tree. -/
theorem chosenSum_node {α : Type} (f : α → ℕ) {T : ItemTree α} (h : T.isNode = true) (c : Choice) :
    chosenSum f T c = Nat.add (chosenSum f T.fst c.fst) (chosenSum f T.snd c.snd) := by
  have h0 (T : ItemTree α) : chosenSum f T .none = 0 := by cases T <;> rfl
  cases T with
  | leaf s => exact (Bool.false_ne_true h).elim
  | node l r =>
    cases c with
    | none => exact (congrArg₂ Nat.add (h0 l) (h0 r)).symm
    | all => rfl
    | left c => exact (congrArg (Nat.add _) (h0 r)).symm
    | right c => exact ((congrArg (fun x => Nat.add x _) (h0 l)).trans (Nat.zero_add _)).symm
    | both a b => rfl

/-- **The partial sums of the two halves of a tree** add up to the partial sum of the tree. -/
theorem partialSum_node {c : DigitClass} {g : ℕ} {T : ItemTree (StoredValue × Label × ℕ)}
    {ch : Choice} {X Y X' Y' : ℕ} (h : T.isNode = true)
    (h1 : partialSum c g T.fst ch.fst X Y = true) (h2 : partialSum c g T.snd ch.snd X' Y' = true) :
    partialSum c g T ch (Nat.add X X') (Nat.add Y Y') = true := by
  replace h1 := Nat.eq_of_beq_eq_true h1
  replace h2 := Nat.eq_of_beq_eq_true h2
  refine Nat.beq_eq.mpr ?_
  rw [chosenSum_node _ h, chosenSum_node _ h]
  simp only [Nat.add_eq] at h1 h2 ⊢
  omega

/-- **The test of a row** from its partial sum and the rest of the test. -/
theorem rowsInCut_of_partialSum {F F₂ : ℕ → Factor} {p : ℕ → PackParams} {g n X Y : ℕ}
    {R : ChosenRow} (hs : partialSum (R.row.cls g) g R.terms (R.choice g) X Y = true)
    (h : rowRest F F₂ p g R n X Y = true) : rowsInCut F F₂ p g [R] n = true := by
  have h0 {a b : Bool} (h : lazyAnd a b = true) : a = true ∧ b = true := by
    rwa [lazyAnd_eq, Bool.and_eq_true] at h
  obtain ⟨h1, h⟩ := h0 h
  obtain ⟨h2, h⟩ := h0 h
  obtain ⟨h3, h⟩ := h0 h
  obtain ⟨h4, h5⟩ := h0 h
  replace hs := Nat.eq_of_beq_eq_true hs
  replace h5 := Nat.eq_of_beq_eq_true h5
  refine lazyAnd_of h1 (lazyAnd_of (lazyAnd_of h2 (lazyAnd_of h3 (lazyAnd_of h4 ?_))) rfl)
  refine Nat.beq_eq.mpr ?_
  simp only [Nat.add_eq] at hs h5 ⊢
  omega

end

end QED.FourLoop.GroupV.Path

end
