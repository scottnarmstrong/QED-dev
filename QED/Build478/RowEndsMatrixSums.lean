/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegCore

/-! # Combining coefficient sum checks -/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

/-- Adjacent column lists satisfying the same sum bounds also pass when joined. -/
theorem sumTest_join {S T : List Col} {m₁ m₂ : ℕ}
    (h : sumTest S m₁ m₂ = true) (h' : sumTest T m₁ m₂ = true) :
    sumTest (S ++ T) m₁ m₂ = true := by
  induction S with
  | nil => exact h'
  | cons c S ih =>
    obtain ⟨hc, hs⟩ := (Bool.and_eq_true _ _).mp h
    change (_ && sumTest (S ++ T) m₁ m₂) = true
    rw [hc, ih hs]
    rfl

end QED.FourLoop.GroupV.LegsGraded.Feed478
