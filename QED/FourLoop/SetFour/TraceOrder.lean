/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceSum

/-!
# The order of the labels of group IV(b)

The lists of labels are sorted for the comparison with the traces: first the digits outside of two
places, then these two digits. The two places depend on the family.

* `labOrder`: the orders of the two families;
* `labOrder_injOn`: different labels have different places in the order.
-/

@[expose] public section

namespace QED.FourLoop.TraceModel

open QED.FourLoop.TraceKernel

/-- The order of the labels: the family `3` has the places `6`, `7`, the others `6`, `9`. -/
def labOrder (f : ℕ) : ℕ → ℕ :=
  if f = 3 then ord 72057589759737855 6 7 else ord 72056562994118655 6 9

theorem labOrder_injOn (f : ℕ) : Set.InjOn (labOrder f) {κ | κ < 16 ^ 14} := by
  rw [labOrder]
  split_ifs
  · exact ord_injOn (by decide +kernel)
  · exact ord_injOn (by decide +kernel)

end QED.FourLoop.TraceModel

end
