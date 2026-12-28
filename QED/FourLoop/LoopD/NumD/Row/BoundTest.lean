/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.SideBoundTest
public import QED.FourLoop.LoopD.NumD.Combined
public import QED.FourLoop.LoopD.NumD.Row.Data

/-!
# The stored bounds and the bounds of the functions
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Row

open QED.FourLoop.LoopB.Passage (boundTest)

noncomputable section

/-- **The stored bounds of the row** are not smaller than the proved bounds of the functions. -/
theorem bound_test : ∀ i : Fin NumD.N, boundTest stored boundB boundPw (S i) i = true := by
  decide +kernel

end

end QED.FourLoop.LoopD.NumD.Row

end
