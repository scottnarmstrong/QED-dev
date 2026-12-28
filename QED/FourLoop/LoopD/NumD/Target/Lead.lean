/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.StoredSystem
public import QED.FourLoop.LoopD.NumD.Target.Functions

/-!
# The multiplier of the target

* `low_ok`, `lead`: the multiplier of the target has exactly the order `12` at `d = 4`.
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage QED.FourLoop.Passage

namespace QED.FourLoop.LoopD.NumD.Target

theorem low_ok : pieces.P.low pieces.ρ pieces.g₀ = true := by
  decide +kernel

theorem home_lt : ∀ j, pieces.home j < pieces.m := by
  decide +kernel

/-- The coefficient of `(d - 4) ^ 12` in the multiplier of the target is not zero. -/
theorem lead : evp (coefL pieces.P pieces.g₀ pieces.ρ) 1 ≠ 0 := by
  have h : (coefL pieces.P pieces.g₀ pieces.ρ).sum ≠ 0 := by decide +kernel
  rw [evp_one]
  exact Int.cast_ne_zero.2 h

end QED.FourLoop.LoopD.NumD.Target

end
