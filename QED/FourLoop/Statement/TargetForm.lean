/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.FourLoop.IsOrderNineCoefficient
public import QED.FourLoop.Statement.OrderNineTarget

/-!
# The approved four-loop goal and the target of the proofs

`QED.FourLoop.IsOrderNineCoefficient` is the approved statement of the complete four-loop goal. The
proofs use the predicate `QED.OrderNine.Target`, which bundles its conditions. The two are the same.
-/

@[expose] public section

namespace QED.FourLoop

/-- The approved four-loop goal is the target of the proofs. -/
theorem isOrderNineCoefficient_iff_target {A : ℝ} :
    IsOrderNineCoefficient A ↔ OrderNine.Target A := by
  unfold OrderNine.Target OrderNine.Window IsOrderNineCoefficient OrderNine.eventual
    OrderNine.control OrderNine.shell OrderNine.test OrderNine.observable OrderNine.through
    OrderNine.limit OrderNine.flavors
  simp only [add_zero, and_imp, forall_eq]

end QED.FourLoop

end
