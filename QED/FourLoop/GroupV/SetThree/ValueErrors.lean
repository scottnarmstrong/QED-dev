/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.ErrorSum
public import QED.FourLoop.GroupV.SetThree.RowAbove.Bounds
public import QED.FourLoop.GroupV.SetThree.RowAbove.Limit
public import QED.FourLoop.GroupV.SetThree.RowBelow.Bounds

/-!
# The sum of all errors of set 3

`sum_all_errors_le` adds the errors of the two rows, of their joint and of the weights at `t = 0`,
and the difference between the limit of the row for `t > 1` and the number of the theorem. The sum
is at most `196608 / 10 ^ 50`.
-/

open Finset

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree

/-- **The sum of all errors**, for the numbers of the two rows. -/
theorem sum_all_errors_le :
    ∑ i : Fin 358, weightTolerance weightError i * valueBound i + RowBelow.errorBound +
      JointAtOne.errorBound + RowAbove.errorBound +
        |RowAbove.limitValue - 196608 * setThreeNumber| ≤ 196608 / 10 ^ 50 :=
  sum_errors_le (by decide +kernel)

end QED.FourLoop.GroupV.SetThree
