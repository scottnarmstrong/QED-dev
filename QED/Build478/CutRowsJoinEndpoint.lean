/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.CutRowsJoin

/-! # Connect the joined physical rows to the retained finite endpoint list -/

@[expose] public section

namespace QED.FourLoop.GroupV.CutRows

open Polynomial Finset Filter Topology
open QED.FourLoop.Passage.Leg
open QED.FourLoop.Ends (theta)

noncomputable section

/-- The Laurent base representation at one row, using the same rational row table as the steps. -/
def BaseAt {N n : ℕ} [NeZero n] (G : ℝ → Fin n → ℝ) (H : ℝ → Fin N → ℝ)
    (P : ℕ → ℕ → FracPoly) (tags : ℕ → RowTag) (a : ℕ) : Prop :=
  Rep H (fun t => G t (Fin.ofNat n (tags a).index)) (tags a).shift
    ((tags a).shift+(tags a).precision) (fun j => (P a j).poly)

/-- Base certificates over two lists combine over their concatenation. -/
theorem base_append {N n : ℕ} [NeZero n] {G : ℝ → Fin n → ℝ} {H : ℝ → Fin N → ℝ}
    {P : ℕ → ℕ → FracPoly} {tags : ℕ → RowTag} {l r : List ℕ}
    (h : ∀ a ∈ l, BaseAt G H P tags a) (h' : ∀ a ∈ r, BaseAt G H P tags a) :
    ∀ a ∈ l ++ r, BaseAt G H P tags a := fun a ha => (List.mem_append.mp ha).elim (h a) (h' a)

/-- A retained endpoint row points to the joined Laurent row from which it is obtained. -/
structure RetainedEntry where
  rowNumber : ℕ
  denominator : ℕ
  row : Further

/-- Build the retained-row interpretation from the row tag and shared rational coefficient table. -/
def RetainedEntry.toRetained (n : ℕ) [NeZero n] (P : ℕ → ℕ → FracPoly)
    (tags : ℕ → RowTag) (e : RetainedEntry) : Retained n :=
  ⟨Fin.ofNat n (tags e.rowNumber).index, (tags e.rowNumber).order,
    (tags e.rowNumber).shift, (tags e.rowNumber).precision, P e.rowNumber, e.denominator, e.row⟩

/-- Check that the retained row number exists and that its integer encoding agrees with the
rational coefficients of the shared Laurent row table. -/
def retainedTest (N count : ℕ) (P : ℕ → ℕ → FracPoly) (tags : ℕ → RowTag)
    (e : RetainedEntry) : Bool :=
  (e.rowNumber < count) && endpointLink N (tags e.rowNumber).shift e.denominator
    (P e.rowNumber) e.row

/-- The joined Laurent representation and the endpoint link certify each retained entry. -/
theorem retained_join {N n count : ℕ} [NeZero n] {G : ℝ → Fin n → ℝ} {H : ℝ → Fin N → ℝ}
    {P : ℕ → ℕ → FracPoly} {tags : ℕ → RowTag} {e : RetainedEntry}
    (hjoin : ∀ a : Fin count, Rep H (theta^[(tags a).order]
      (fun t => G t (Fin.ofNat n (tags a).index))) (tags a).shift
      ((tags a).shift+(tags a).precision) (fun j => (P a j).poly))
    (h : retainedTest N count P tags e = true) : (e.toRetained n P tags).Certified G H := by
  obtain ⟨ha, hl⟩ := (Bool.and_eq_true _ _).mp h
  exact ⟨hjoin ⟨e.rowNumber, of_decide_eq_true ha⟩, hl⟩

/-- Combine two lists of checked retained rows. -/
theorem retained_append {N count : ℕ} {P : ℕ → ℕ → FracPoly} {tags : ℕ → RowTag}
    {l r : List RetainedEntry} (h : l.all (retainedTest N count P tags) = true)
    (h' : r.all (retainedTest N count P tags) = true) :
    (l ++ r).all (retainedTest N count P tags) = true := by rw [List.all_append, h, h']; rfl

end

end QED.FourLoop.GroupV.CutRows
