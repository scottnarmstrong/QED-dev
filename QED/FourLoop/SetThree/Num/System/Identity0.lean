/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.System.Packed

/-!
# The closed system of group III: the identities, part 1

The identities `C' + C D = B C + R` for the rows
1, ..., 31.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.System

/-- The rows in this file. -/
def rowList0 : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 27, 28, 29, 30, 31]

theorem check0 : systemN 400 110 3 data.n data.m data.toSys cNat dNat bNat
    (data.orders (data.τ + data.κ)) rowList0 = true := by
  decide +kernel

theorem rows0 : ∀ i ∈ rowList0,
    RowHolds data.toSys data.n data.m (data.orders (data.τ + data.κ)) i :=
  (systemN_ok check0 u_eq dm_eq bm_eq orders_le).2

end QED.FourLoop.SetThree.Num.System

end
