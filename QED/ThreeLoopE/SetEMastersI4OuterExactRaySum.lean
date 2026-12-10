/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactRatioValue

/-!
# Set (e), master I₄: finite arithmetic sums

The scalar terms of the mapped numerator are kept in lists.
Their finite-expression sum has the ordinary real sum as its value.
-/

@[expose] public section

namespace QED.ThreeLoopE

/-- Add a finite list of scalar expressions. -/
def i4ExactFiniteListSum : List I4ExactFiniteValue → I4ExactFiniteValue
  | [] => .constant 0
  | A :: u => .add A (i4ExactFiniteListSum u)

theorem i4_exact_finite_list_sum_value (y : ℝ) (u : List I4ExactFiniteValue) :
    (i4ExactFiniteListSum u).value y = (u.map (I4ExactFiniteValue.value y)).sum := by
  induction u with
  | nil => simp [i4ExactFiniteListSum]
  | cons A u ih => simp only [i4ExactFiniteListSum, I4ExactFiniteValue.value, List.map_cons,
      List.sum_cons, ih]

end QED.ThreeLoopE

end
