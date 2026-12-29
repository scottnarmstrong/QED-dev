/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.ErrorSum
public import QED.FourLoop.GroupV.SetThree.RowBelow.AtZero
public import QED.FourLoop.GroupV.SetThree.RowBelow.ChangeTest0

/-!
# The weights of the values at `t = 0` for the first row of set 3

The limit of the first row at `t = 0` gives each function of the path a weight. The weights are the
row vector `limitWeights / limitDenominator` of the limits, times the constant terms of the matrix
of the change of the functions. `abs_weight_sub_le_weightTolerance` compares them with the
coefficients of the final integrals.
-/

open Finset
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.RowBelow

/-- The test of the weights of all functions of the path. -/
private theorem weightTest_limits : weightTest limits.get limitWeights.get limitDenominator
    targetWeight (weightTolerance weightError) functionMatrix.columns 0 = true := by
  decide +kernel

/-- **The weights of the first row at `t = 0`** are close to the coefficients of the final
integrals. -/
theorem abs_weight_sub_le_weightTolerance (i : Fin 358) :
    |(∑ j : Fin size, if limits.get j then
        finCon [(block0_0, atZero0), (block0_1, atZero1)] 0 3 16 0 42 further.used
          (fun j => .bd (functionExponents.get j) 16) limits.get j *
            (storedMatrix size 358 functionMatrix j i).coeff 0 else 0) -
      ∑ k ∈ range 123 with finalPathIndex k = i, finalLeadingCoefficient k| ≤
        weightTolerance weightError i := by
  have h := change_test
  simp only [ChangeData.globalTest, Bool.and_eq_true] at h
  exact abs_weight_sub_sum_le (by decide +kernel) h.2.1.1 h.2.1.2 weightTest_limits
    (fun j hj _ => finCon_eq j hj) i

end QED.FourLoop.GroupV.SetThree.RowBelow
