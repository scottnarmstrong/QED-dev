/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Long.Relations
public import QED.FourLoop.LoopC.NumC.Point.Rel211.Good
public import QED.FourLoop.LoopC.NumC.Point.RelV.Good

/-!
# The two values at `x = 1`

* `pointZero`: **the two combinations of labels in `PointZero` tend to zero for `d → 4`**, from one
  certificate for each.
-/

@[expose] public section

namespace QED.FourLoop.LoopC.NumC.Long

/-- The combinations of `pointTerms` are those of the two certificates. -/
theorem pointTerms_eq : pointTerms = [Point.Rel211.terms, Point.RelV.terms] := by
  decide +kernel

/-- **The condition at `x = 1`.** -/
theorem pointZero : PointZero := by
  rw [PointZero, pointTerms_eq]
  intro b hb
  rcases List.mem_cons.1 hb with rfl | hb
  · exact Point.Rel211.tendsto_zero
  · rw [List.mem_singleton.1 hb]
    exact Point.RelV.tendsto_zero

end QED.FourLoop.LoopC.NumC.Long

end
