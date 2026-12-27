/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.System.Packed

/-!
# The closed system of group III: the identities, part 2

The identities `C' + C D = B C + R` for the rows
32, 33, 34, 35, 36, 37, 38, 39, 0, 40.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.System

/-- The rows in this file. -/
def rowList1 : List ℕ :=
  [32, 33, 34, 35, 36, 37, 38, 39, 0, 40]

theorem check1 : systemN 400 110 3 data.n data.m data.toSys cNat dNat bNat
    (data.orders (data.τ + data.κ)) rowList1 = true := by
  decide +kernel

theorem rows1 : ∀ i ∈ rowList1,
    RowHolds data.toSys data.n data.m (data.orders (data.τ + data.κ)) i :=
  (systemN_ok check1 u_eq dm_eq bm_eq orders_le).2

end QED.FourLoop.SetThree.Num.System

end
