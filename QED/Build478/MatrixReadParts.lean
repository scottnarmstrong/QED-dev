/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.MatrixReuse

/-! # Check a large left row in consecutive parts -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.FastMatrix

noncomputable section

def RowTarget.inputs (a : RowTarget) (index : Nat → Nat) (t : Tree) : List Input :=
  a.jets.map fun j => ⟨j.num a.den 4, (atJet index t j).1, (atJet index t j).2⟩

/-- The readings for one half-open interval of the row are accepted. -/
def RowTarget.AcceptedPart (a : RowTarget) (index : Nat → Nat) (t : Tree)
    (g : Grid) (b : Bound) (lo k : Nat) : Prop :=
  FastMatrix.Accepted g b (((a.inputs index t).drop lo).take k)

theorem checkInputs_append (g : Grid) (b : Bound) (l r : List Input) :
    checkInputs g b (l ++ r) = (checkInputs g b l && checkInputs g b r) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change (Input.read g b p && checkInputs g b (l ++ r)) =
      ((Input.read g b p && checkInputs g b l) && _)
    rw [ih, Bool.and_assoc]

theorem joinAccepted {a : RowTarget} {index : Nat → Nat} {t : Tree} {g : Grid}
    {b : Bound} {lo n m : Nat} (x : a.AcceptedPart index t g b lo n)
    (y : a.AcceptedPart index t g b (lo+n) m) : a.AcceptedPart index t g b lo (n+m) := by
  unfold RowTarget.AcceptedPart at *
  unfold Accepted at *
  rw [List.take_add, List.drop_drop, checkInputs_append, x, y]
  rfl

theorem completeAccepted {a : RowTarget} {index : Nat → Nat} {t : Tree} {g : Grid}
    {b : Bound} {n : Nat} (hn : a.jets.length = n) (h : a.AcceptedPart index t g b 0 n) :
    a.Accepted index t g b := by
  change Accepted g b (a.inputs index t)
  unfold RowTarget.AcceptedPart at h
  have hlen : (a.inputs index t).length = a.jets.length := by simp [RowTarget.inputs]
  rwa [List.drop_zero, ← hn, ← hlen, List.take_length] at h

end

end QED.FourLoop.GroupV.Path.FormC.FastMatrix

end
