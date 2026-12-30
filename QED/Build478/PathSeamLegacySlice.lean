/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QED.Build478.PathSeamUpper

/-! # Join upper source blocks checked against consecutive input slices -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.PathSeam

noncomputable section

private theorem appendChecks {A : Bank} {xs ys as bs : List Term} {gs hs : List Grid}
    (head : upperSlots A xs ys gs = true) (tail : upperSlots A as bs hs = true) :
    upperSlots A (xs ++ as) (ys ++ bs) (gs ++ hs) = true := by
  induction xs generalizing ys gs with
  | nil => cases ys <;> cases gs <;> simp_all [upperSlots]
  | cons x xs ih =>
    cases ys with
    | nil => simp [upperSlots] at head
    | cons y ys =>
      cases gs with
      | nil => simp [upperSlots] at head
      | cons g gs =>
        simp only [upperSlots, Bool.and_eq_true] at head
        simp only [List.cons_append, upperSlots, Bool.and_eq_true]
        exact ⟨head.1, ih head.2⟩

/-- A source block passes the grid tests against a consecutive input slice. -/
def UpperSlice (A : Bank) (source input : List Term) (first count : Nat) : Prop :=
  ∃ gs, upperSlots A source ((input.drop first).take count) gs = true

/-- The computed slot checks certify this slice. -/
theorem UpperSlice.ofSlots {A : Bank} {source input : List Term} {first count : Nat}
    {gs : List Grid}
    (h : upperSlots A source ((input.drop first).take count) gs = true) :
    UpperSlice A source input first count := ⟨gs, h⟩

/-- Joining consecutive slices appends their source blocks in order. -/
theorem UpperSlice.join {A : Bank} {left right input : List Term} {first n m : Nat}
    (a : UpperSlice A left input first n) (b : UpperSlice A right input (first + n) m) :
    UpperSlice A (left ++ right) input first (n + m) := by
  obtain ⟨gs, ha⟩ := a
  obtain ⟨hs, hb⟩ := b
  refine ⟨gs ++ hs, ?_⟩
  simp only [List.take_add, List.drop_drop]
  exact appendChecks ha hb

/-- A checked slice covering the entire input transfers the limiting identity. -/
theorem UpperSlice.closed {A : Bank} {S : QED.Algebra.RowCert.Side}
    {source input : List Term} {n : Nat} (closed : LowerJoin.Closed A S source)
    (len : input.length ≤ n) (slice : UpperSlice A source input 0 n) :
    LowerJoin.Closed A S input := by
  obtain ⟨gs, h⟩ := slice
  apply upperInput closed (List.Perm.refl _) (List.Perm.refl _) (gs := gs)
  simpa only [List.drop_zero, List.take_of_length_le len] using h

end

end QED.FourLoop.GroupV.Path.FormC.PathSeam

end
