/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.System.Packed

/-!
# The closed system of group III: the identities, part 5

The identities `C' + C D = B C + R` for the rows
48, 49, with larger bounds for the coefficients.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.System

/-- The rows in this file. -/
def rowList4 : List ℕ :=
  [48, 49]

theorem check4 : systemN 440 110 3 data.n data.m data.toSys cNat dNat bNat
    (data.orders (data.τ + data.κ)) rowList4 = true := by
  decide +kernel

theorem rows4 : ∀ i ∈ rowList4,
    RowHolds data.toSys data.n data.m (data.orders (data.τ + data.κ)) i :=
  (systemN_ok check4 u_eq dm_eq bm_eq orders_le).2

end QED.FourLoop.SetThree.Num.System

end
