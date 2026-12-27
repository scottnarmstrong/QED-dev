/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.System.Packed

/-!
# The closed system of group III: the identities, part 4

The identities `C' + C D = B C + R` for the rows
45, 46, 47.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.System

/-- The rows in this file. -/
def rowList3 : List ℕ :=
  [45, 46, 47]

theorem check3 : systemN 400 110 3 data.n data.m data.toSys cNat dNat bNat
    (data.orders (data.τ + data.κ)) rowList3 = true := by
  decide +kernel

theorem rows3 : ∀ i ∈ rowList3,
    RowHolds data.toSys data.n data.m (data.orders (data.τ + data.κ)) i :=
  (systemN_ok check3 u_eq dm_eq bm_eq orders_le).2

end QED.FourLoop.SetThree.Num.System

end
