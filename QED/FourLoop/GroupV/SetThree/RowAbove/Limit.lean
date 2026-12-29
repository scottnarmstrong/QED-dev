/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Data.Rat.Init

/-!
# The limit at infinity of the row for `t > 1`

The rational number `limitValue`, which a program has written, in hexadecimal digits. The module
`QED.FourLoop.GroupV.SetThree.RowAbove.ToInfinity` proves that it is the limit of the row.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.RowAbove

/-- The limit at infinity of the row for `t > 1`. -/
def limitValue : ℚ :=
  -0x3bb45501b75c5b11e6d65c0cae54d7c21b3ddfa2a80d98a4063c6a95da2326a848011a28f5fc30f1ba37a04ed1 /
    0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000

end QED.FourLoop.GroupV.SetThree.RowAbove
