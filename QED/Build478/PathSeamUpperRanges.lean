/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QED.Build478.PathSeamUpper

/-! # Join independently checked ranges of an upper insertion -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.PathSeam

noncomputable section

private theorem appendSlots {A : Bank} {xs ys as bs : List Term} {gs hs : List Grid}
    (h : upperSlots A xs ys gs = true) (tail : upperSlots A as bs hs = true) :
    upperSlots A (xs ++ as) (ys ++ bs) (gs ++ hs) = true := by
  induction xs generalizing ys gs with
  | nil => cases ys <;> cases gs <;> simp_all [upperSlots]
  | cons x xs ih =>
    cases ys with
    | nil => simp [upperSlots] at h
    | cons y ys =>
      cases gs with
      | nil => simp [upperSlots] at h
      | cons g gs =>
        simp only [upperSlots, Bool.and_eq_true] at h
        simp only [List.cons_append, upperSlots, Bool.and_eq_true]
        exact ⟨h.1, ih h.2⟩

/-- Two equal-length slices pass the upper slot tests for some grid list. -/
def UpperRange (A : Bank) (xs ys : List Term) (first count : Nat) : Prop :=
  ∃ gs, upperSlots A ((xs.drop first).take count) ((ys.drop first).take count) gs = true

/-- The computed grid tests give a checked slice of the upper insertion. -/
theorem UpperRange.ofSlots {A : Bank} {xs ys : List Term} {first count : Nat}
    {gs : List Grid}
    (h : upperSlots A ((xs.drop first).take count) ((ys.drop first).take count) gs = true) :
    UpperRange A xs ys first count := ⟨gs, h⟩

/-- Adjacent checked slices supply one larger checked slice. -/
theorem UpperRange.join {A : Bank} {xs ys : List Term} {first left right : Nat}
    (a : UpperRange A xs ys first left) (b : UpperRange A xs ys (first + left) right) :
    UpperRange A xs ys first (left + right) := by
  obtain ⟨gs, ha⟩ := a
  obtain ⟨hs, hb⟩ := b
  refine ⟨gs ++ hs, ?_⟩
  simp only [List.take_add, List.drop_drop]
  exact appendSlots ha hb

/-- A range covering both lists transfers the upper limiting identity. -/
theorem UpperRange.closed {A : Bank} {S : QED.Algebra.RowCert.Side}
    {xs ys : List Term} {n : Nat} (closed : LowerJoin.Closed A S xs)
    (xlen : xs.length ≤ n) (ylen : ys.length ≤ n) (range : UpperRange A xs ys 0 n) :
    LowerJoin.Closed A S ys := by
  obtain ⟨gs, h⟩ := range
  apply upperInput closed (List.Perm.refl _) (List.Perm.refl _) (gs := gs)
  simpa only [List.drop_zero, List.take_of_length_le xlen, List.take_of_length_le ylen] using h

end

end QED.FourLoop.GroupV.Path.FormC.PathSeam

end
