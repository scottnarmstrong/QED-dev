/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Rows.WeightTest
public import QED.FourLoop.GroupV.SetThree.JointAtOne.Weights
public import QED.FourLoop.GroupV.SetThree.Number
public import QED.FourLoop.GroupV.SetThree.RowBelow.FunctionMatrix
public import QED.FourLoop.GroupV.SetThree.TargetWeights

/-!
# The weights at `t = 0` and the sum of all errors of set 3

The value of set 3 has five errors: the weights of the first row at `t = 0` differ from the
coefficients of the final integrals, each row has an error, the joint of the rows at `t = 1` has an
error, and the limit of the second row differs from the number of the theorem.

* `abs_weight_sub_sum_le`: the weights at `t = 0` differ by at most `weightTolerance weightError`,
  if the test of the numbers of the row at `t = 0` is true;
* `sum_errors_le`: the sum of all errors is at most `196608 / 10 ^ 50`, if this is true with the
  common bound for the first of them.
-/

open Finset
open QED.FourLoop.Passage QED.FourLoop.GroupV.Rows

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree

/-- The largest difference of a weight at `t = 0` from its number in the theorem. -/
def weightError : ℚ := 1 / 10 ^ 64

/-- `weightError` is not negative. -/
theorem weightError_nonneg : 0 ≤ weightError := by
  rw [weightError]
  positivity

/-- **The weights at `t = 0`** against the coefficients of the final integrals. The row vector `f`
is `x / d` at the functions with the mark `con`, and `h₁`, `h₂` say that the matrix and its columns
have the same entries. -/
theorem abs_weight_sub_sum_le {con : ℕ → Bool} {x : ℕ → ℤ} {d : ℕ} {f : ℕ → ℚ} (hd : 0 < d)
    (h₁ : entriesTest RowBelow.functionMatrix.columns.tree.get 358 RowBelow.functionMatrix 0 = true)
    (h₂ : entriesTest RowBelow.functionMatrix.tree.get 354 RowBelow.functionMatrix.columns 0 = true)
    (h : weightTest con x d targetWeight (weightTolerance weightError)
      RowBelow.functionMatrix.columns 0 = true)
    (hf : ∀ j < 354, con j = true → f j = x j / d) (i : Fin 358) :
    |(∑ j : Fin 354, if con j then
        f j * (storedMatrix 354 358 RowBelow.functionMatrix j i).coeff 0 else 0) -
      ∑ k ∈ range 123 with finalPathIndex k = i, finalLeadingCoefficient k| ≤
        weightTolerance weightError i := by
  rw [sum_finalLeadingCoefficient]
  exact abs_weight_sub_le RowBelow.functionMatrix.tree_eq RowBelow.functionMatrix.columns.tree_eq
    h₁ h₂ hd (weightTolerance_nonneg weightError_nonneg) h hf i

/-- **The sum of all errors**: `ε₁` and `ε₂` are the errors of the two rows, `u` is the limit of
the second row. -/
theorem sum_errors_le {ε₁ ε₂ u : ℚ} (h : 358 * (weightError * 23032297522036) + ε₁ +
      JointAtOne.errorBound + ε₂ + |u - 196608 * setThreeNumber| ≤ 196608 / 10 ^ 50) :
    ∑ i : Fin 358, weightTolerance weightError i * valueBound i + ε₁ + JointAtOne.errorBound + ε₂ +
      |u - 196608 * setThreeNumber| ≤ 196608 / 10 ^ 50 := by
  have h1 := sum_weightTolerance_mul_valueBound_le weightError_nonneg
  linarith

end QED.FourLoop.GroupV.SetThree
