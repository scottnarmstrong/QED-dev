/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Rows.EndTest

/-! # Consecutive ranges of the retained row shape tests -/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows

/-- The retained rows in a range have the required degrees and sorted entries. -/
def readoutShapeRange (Xs : List Further) (d a n : ℕ) : Bool :=
  furtherDeg ((Xs.drop a).take n) d && rowsSorted ((Xs.drop a).take n)

/-- Two adjacent row shape checks imply the check on their union. -/
theorem readoutShapeAppend {Xs : List Further} {d a n m : ℕ}
    (h : readoutShapeRange Xs d a n = true)
    (h' : readoutShapeRange Xs d (a+n) m = true) :
    readoutShapeRange Xs d a (n+m) = true := by
  unfold readoutShapeRange at *
  rw [List.take_add, List.drop_drop]
  simp only [furtherDeg, rowsSorted, List.all_append, Bool.and_eq_true] at h h' ⊢
  exact ⟨⟨h.1, h'.1⟩, h.2, h'.2⟩

/-- A shape check covering the entire list proves both of its required tests. -/
theorem readoutShapeAll {Xs : List Further} {d n : ℕ} (hn : Xs.length ≤ n)
    (h : readoutShapeRange Xs d 0 n = true) :
    furtherDeg Xs d = true ∧ rowsSorted Xs = true := by
  simpa [readoutShapeRange, List.take_of_length_le hn, Bool.and_eq_true] using h

end QED.FourLoop.GroupV.LegsGraded.Feed478
