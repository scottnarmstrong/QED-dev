/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LinkPattern

/-!
# Group IV(b): the check of the powers for the arrangement `2`
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Link

/-- All products of the subtracted loop for the arrangement `2` pass the check. -/
theorem subCheck_two : ∀ w, subCheck 2 w = true := by decide +kernel

end QED.FourLoop.LoopB.Link

end
