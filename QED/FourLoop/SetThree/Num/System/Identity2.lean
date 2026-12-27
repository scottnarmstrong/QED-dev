/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.System.Packed

/-!
# The closed system of group III: the identities, part 3

The identities `C' + C D = B C + R` for the rows
41, 42, 43, 44.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.System

/-- The rows in this file. -/
def rowList2 : List ℕ :=
  [41, 42, 43, 44]

theorem check2 : systemN 400 110 3 data.n data.m data.toSys cNat dNat bNat
    (data.orders (data.τ + data.κ)) rowList2 = true := by
  decide +kernel

theorem rows2 : ∀ i ∈ rowList2,
    RowHolds data.toSys data.n data.m (data.orders (data.τ + data.κ)) i :=
  (systemN_ok check2 u_eq dm_eq bm_eq orders_le).2

end QED.FourLoop.SetThree.Num.System

end
