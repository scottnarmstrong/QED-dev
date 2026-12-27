/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LinkPattern

/-!
# Group IV(b): the check of the powers for the arrangement `0`

This file also has the products with a mass insertion.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Link

/-- All products of the subtracted loop for the arrangement `0` pass the check. -/
theorem subCheck_zero : ∀ w, subCheck 0 w = true := by decide +kernel

/-- All products with a mass insertion pass the check. -/
theorem massCheck_all : ∀ w, massCheck w = true := by decide +kernel

end QED.FourLoop.LoopB.Link

end
