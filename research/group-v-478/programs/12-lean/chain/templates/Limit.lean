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
`QED.FourLoop.GroupV.@@NS@@.RowAbove.ToInfinity` proves that it is the limit of the row.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.@@NS@@.RowAbove

/-- The limit at infinity of the row for `t > 1`. -/
def limitValue : ℚ :=
@@limit@@

end QED.FourLoop.GroupV.@@NS@@.RowAbove
