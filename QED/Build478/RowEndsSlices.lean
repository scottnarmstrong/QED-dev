/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.FeedEndCore

/-! # Joining consecutive checks on the end charts -/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows

/-- Join the checks of two pieces of the same column list. -/
theorem FiniteSlice.recombine {L : LegData} {a n m : ℕ} {S : List Col}
    (h : FiniteSlice L a n (S.take n)) (k : FiniteSlice L (a + n) m (S.drop n)) :
    FiniteSlice L a (n + m) S := by
  simpa only [List.take_append_drop] using h.join k

end QED.FourLoop.GroupV.LegsGraded.Feed478
