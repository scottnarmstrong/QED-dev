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

/-- A source block and an input block pass the same slot checks. -/
def UpperBlock (A : Bank) (source input : List Term) : Prop :=
  ∃ gs, upperSlots A source input gs = true

/-- The computed slot checks certify this slice. -/
theorem UpperBlock.ofSlots {A : Bank} {source input : List Term} {gs : List Grid}
    (h : upperSlots A source input gs = true) : UpperBlock A source input := ⟨gs, h⟩

/-- Appending the checked blocks in the same order preserves their slot checks. -/
theorem UpperBlock.join {A : Bank} {left right xs ys : List Term}
    (a : UpperBlock A left xs) (b : UpperBlock A right ys) :
    UpperBlock A (left ++ right) (xs ++ ys) := by
  obtain ⟨gs, ha⟩ := a
  obtain ⟨hs, hb⟩ := b
  exact ⟨gs ++ hs, appendChecks ha hb⟩

/-- The checked source and input blocks have the same limiting identity. -/
theorem UpperBlock.closed {A : Bank} {S : QED.Algebra.RowCert.Side}
    {source input : List Term} (closed : LowerJoin.Closed A S source)
    (block : UpperBlock A source input) :
    LowerJoin.Closed A S input := by
  obtain ⟨gs, h⟩ := block
  exact upperInput closed (List.Perm.refl _) (List.Perm.refl _) (gs := gs) h

end

end QED.FourLoop.GroupV.Path.FormC.PathSeam

end
