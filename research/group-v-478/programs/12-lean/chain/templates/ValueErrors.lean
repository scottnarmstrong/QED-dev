/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.@@NS@@.ErrorSum
public import QED.FourLoop.GroupV.@@NS@@.RowAbove.Bounds
public import QED.FourLoop.GroupV.@@NS@@.RowAbove.Limit
public import QED.FourLoop.GroupV.@@NS@@.RowBelow.Bounds

/-!
# The sum of all errors of @@NAME@@

@@if real@@
`sum_all_errors_le` adds the errors of the two rows, of their joint, of the weights at `t = 0` and
of the limit of the row for `t > 1`, and the difference between the rational number close to this
limit and the number of the theorem. The sum is at most `@@factor@@ / 10 ^ @@digits@@`.
@@else@@
`sum_all_errors_le` adds the errors of the two rows, of their joint and of the weights at `t = 0`,
and the difference between the limit of the row for `t > 1` and the number of the theorem. The sum
is at most `@@factor@@ / 10 ^ @@digits@@`.
@@fi@@
-/

open Finset

@[expose] public section

namespace QED.FourLoop.GroupV.@@NS@@

/-- **The sum of all errors**, for the numbers of the two rows. -/
theorem sum_all_errors_le :
    ∑ i : Fin @@NF@@, weightTolerance weightError i * valueBound i + RowBelow.errorBound +
@@if real@@
      JointAtOne.errorBound + RowAbove.errorBound + RowAbove.limitError +
@@else@@
      JointAtOne.errorBound + RowAbove.errorBound +
@@fi@@
        |RowAbove.limitValue - @@factor@@ * @@number@@| ≤ @@factor@@ / 10 ^ @@digits@@ :=
  sum_errors_le (by decide +kernel)

end QED.FourLoop.GroupV.@@NS@@
