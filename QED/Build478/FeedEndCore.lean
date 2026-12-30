/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Rows.LegParts

/-! # Joining consecutive checks on the end charts -/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows

/-- Consecutive columns of a finite end chart pass the residual test. -/
def FiniteSlice (L : LegData) (a n : ℕ) (S : List Col) : Prop :=
  S.length = n ∧ finPart S L a = true

/-- Consecutive columns of the infinite chart pass the residual test. -/
def InfiniteSlice (L : LegData) (a n : ℕ) (S : List Col) : Prop :=
  S.length = n ∧ farPart S L a = true

/-- Append finite-chart checks with contiguous column numbers. -/
theorem FiniteSlice.join {L : LegData} {a n m : ℕ} {S T : List Col}
    (h : FiniteSlice L a n S) (k : FiniteSlice L (a + n) m T) :
    FiniteSlice L a (n + m) (S ++ T) :=
  ⟨by rw [List.length_append, h.1, k.1],
    finPart_append S T a h.2 (by simpa only [h.1] using k.2)⟩

/-- Append infinite-chart checks with contiguous column numbers. -/
theorem InfiniteSlice.join {L : LegData} {a n m : ℕ} {S T : List Col}
    (h : InfiniteSlice L a n S) (k : InfiniteSlice L (a + n) m T) :
    InfiniteSlice L a (n + m) (S ++ T) :=
  ⟨by rw [List.length_append, h.1, k.1],
    farPart_append S T a h.2 (by simpa only [h.1] using k.2)⟩

end QED.FourLoop.GroupV.LegsGraded.Feed478
