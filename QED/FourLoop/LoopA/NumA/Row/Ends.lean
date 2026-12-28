/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.NumA.Row.Names
public import QED.FourLoop.LoopA.NumA.Row.EndZeroTest
public import QED.FourLoop.LoopA.NumA.Row.EndZeroDer
public import QED.FourLoop.LoopA.NumA.Row.EndInfTest
public import QED.FourLoop.LoopA.NumA.Row.EndInfDer

/-!
# The ends of the row
-/

@[expose] public section

namespace QED.FourLoop.LoopA.NumA.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

/-- **The conditions of the row at `0`.** -/
theorem zero_ok : FinEnd (leg0.zip zeroEnds) stored.sys N 0 1 1 0 7 zeroRows zeroSize
    zeroRowSize := by
  have two {P : Block × EndData → Prop} (h0 : P (b0_0, zeroEnd0)) (h1 : P (b0_1, zeroEnd1)) :
      ∀ B ∈ leg0.zip zeroEnds, P B := by
    change ∀ B ∈ [(b0_0, zeroEnd0), (b0_1, zeroEnd1)], P B
    simpa using And.intro h0 h1
  have h := res0.sound
  have h0 := zero_first0
  have h1 := zero_first1
  rw [withCols_eq] at h0 h1
  exact ⟨two ⟨(h b0_0 (by simp [leg0])).1, rfl, rfl, rfl⟩
    ⟨(h b0_1 (by simp [leg0])).1, rfl, rfl, rfl⟩, zero_deg, two zero_test0 zero_test1, _, _,
    withCols_eq 1 cs _ ▸ sum_ok, two h0 h1⟩

/-- **The conditions of the row at infinity.** -/
theorem inf_ok : FarEnd ((legFar.map Prod.fst).zip infEnds) stored.sys N 1 32 0 27 infRows infSize
    infRowSize := by
  have one {P : (Block × ℕ) × EndData → Prop} (h0 : P ((b9_0, 0), infEnd0)) :
      ∀ B ∈ (legFar.map Prod.fst).zip infEnds, P B := by
    change ∀ B ∈ [((b9_0, 0), infEnd0)], P B
    simpa using h0
  have h0 := inf_first0
  rw [withCols_eq] at h0
  exact ⟨one ⟨(res9.sound ((b9_0, 0), first0) (by simp [legFar])).1, rfl, rfl⟩, inf_deg,
    one inf_test0, _, _, withCols_eq 1 cs _ ▸ sum_ok, one h0⟩

end

end QED.FourLoop.LoopA.NumA.Row
