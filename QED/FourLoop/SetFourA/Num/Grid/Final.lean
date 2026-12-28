/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.GroupTheorem
import QED.FourLoop.LoopA.NumA.Decimals

/-!
# Group IV(a): the coefficient to 20 decimals

The two statements of this file follow from `LoopA.NumA.coefficient_IVa_near`, which gives the
coefficient with an error of at most `10⁻⁵⁰`.
-/

public section

namespace QED.FourLoop.SetFourA.Num.GridData

/-- **The decimals of the coefficient of group IV(a)**, with the value as a binary fraction. -/
theorem coefficient_near {A : ℝ} (hA : IsOrderNineLimit (fun C g => IsSetIVa C g) A) :
    |A - ((194335363085452405057505860157402 : ℤ) / 2 ^ 108 : ℝ)| ≤ 1 / 10 ^ 20 := by
  have h := LoopA.NumA.coefficient_IVa_near hA
  rw [abs_le] at h ⊢
  norm_num at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- **The coefficient of group IV(a) to 20 decimals.** -/
theorem coefficient_decimals {A : ℝ} (hA : IsOrderNineLimit (fun C g => IsSetIVa C g) A) :
    |A - 5988420720314218204646 / 10 ^ 22| ≤ 1 / 10 ^ 20 := by
  have h := LoopA.NumA.coefficient_IVa_near hA
  rw [abs_le] at h ⊢
  norm_num at h ⊢
  constructor <;> linarith [h.1, h.2]

end QED.FourLoop.SetFourA.Num.GridData

end
