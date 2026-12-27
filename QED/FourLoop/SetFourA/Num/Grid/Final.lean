/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Sum
public import QED.FourLoop.SetFourA.Num.Decimals

/-!
# Group IV(a): the decimals of the coefficient

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk

namespace QED.FourLoop.SetFourA.Num.GridData

theorem ruleError_check :
    Budget.budgetCheck 256 Budget.provedBounds grid (1 / 10 ^ 43) (6 / 10 ^ 21) = true := by
  decide +kernel

/-- **The decimals of the coefficient of group IV(a)**, with the value as a binary fraction. -/
theorem coefficient_near {A : ℝ} (hA : IsOrderNineLimit (fun C g => IsSetIVa C g) A) :
    |A - ((194335363085452405057505860157402 : ℤ) / 2 ^ 108 : ℝ)| ≤ 1 / 10 ^ 20 :=
  coefficient_IVa_near_of hA ruleError_check gridRules_fit gridSum_near (by norm_num)

/-- **The coefficient of group IV(a) to 20 decimals.** -/
theorem coefficient_decimals {A : ℝ} (hA : IsOrderNineLimit (fun C g => IsSetIVa C g) A) :
    |A - 5988420720314218204646 / 10 ^ 22| ≤ 1 / 10 ^ 20 := by
  have h : |A - ((194335363085452405057505860157402 : ℤ) / 2 ^ 108 : ℝ)| ≤ ((6 / 10 ^ 21 : ℚ) : ℝ) +
      ((973571398211 : ℤ) / 2 ^ 108 : ℝ) :=
    Link.coefficient_IVa_iff.1 hA ▸
      decimals (Budget.ruleError ruleError_check gridRules_fit) gridSum_near
  rw [abs_le] at h ⊢
  norm_num at h ⊢
  constructor <;> linarith [h.1, h.2]

end QED.FourLoop.SetFourA.Num.GridData
