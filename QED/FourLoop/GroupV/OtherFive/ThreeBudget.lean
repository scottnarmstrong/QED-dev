/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.ValueErrors

/-!
# The error available to set 3 in the sum for group V

The two rows and their joint already give enough precision to use a fifth of the
full error. This is the same sum of rational error terms as for set 3 alone.
-/

open Finset

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

open QED.FourLoop.GroupV.SetThree

/-- The weight error, both transport errors, the joint error and the final
rounding error together use at most two units of the last place at precision 51. -/
theorem sum_all_errors_le_joint :
    ∑ i : Fin 358, weightTolerance weightError i * valueBound i + RowBelow.errorBound +
      JointAtOne.errorBound + RowAbove.errorBound +
        |RowAbove.limitValue - 196608 * setThreeNumber| ≤ 196608 * 2 / 10 ^ 51 := by
  have h := sum_weightTolerance_mul_valueBound_le weightError_nonneg
  exact (add_le_add (add_le_add (add_le_add (add_le_add h le_rfl) le_rfl) le_rfl)
    le_rfl).trans (by decide +kernel)

end QED.FourLoop.GroupV.OtherFive
