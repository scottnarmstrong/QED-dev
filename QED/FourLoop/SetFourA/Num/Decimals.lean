/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.GroupTheorem
public import QED.FourLoop.SetFourA.Num.BudgetFinal
public import QED.FourLoop.SetFourA.Num.ReductionClosed

/-!
# Group IV(a): from the finite sum to the decimals of the coefficient

`coefficientIVa_near_of` bounds the distance of the coefficient `a1EightSetIVa` from a number `v`.
Its hypotheses are

* `check`: the computation which bounds the error of the grid `g` for rules with the defect `δ`;
* `fits`: the rules `R` have this defect for all orders of the grid;
* `nodes`: the finite sum is within `ε₂` of `v`;
* `total`: the two errors are together at most `1 / 10 ^ N`.

`coefficient_IVa_near_of` is the same statement for every coefficient of the group. The hypotheses
are not proved in this file. `closed_nodeSum` removes the
assumption `ClosedForm` from a bound for the finite sum; it is proved in `closedForm`.
-/

@[expose] public section

namespace QED.FourLoop.SetFourA.Num

open QED.TotalProof.Lbl (a1EightSetIVa)

variable {P N : ℕ} {g : Grid} {δ ε₁ : ℚ} {R : RuleFamily} {v ε₂ : ℝ}

/-- A bound for the finite sum which uses the closed form of the integrand holds without this
assumption. -/
theorem closed_nodeSum (nodes : ClosedForm → NodeSum R g v ε₂) : NodeSum R g v ε₂ :=
  nodes closedForm

/-- **The decimals of the coefficient of group IV(a)**, from the finite sum. -/
theorem coefficientIVa_near_of (check : Budget.budgetCheck P Budget.provedBounds g δ ε₁ = true)
    (fits : R.Fits g δ) (nodes : NodeSum R g v ε₂) (total : ε₁ + ε₂ ≤ 1 / 10 ^ N) :
    |a1EightSetIVa - v| ≤ 1 / 10 ^ N :=
  (decimals (Budget.ruleError check fits) nodes).trans total

/-- Every coefficient of group IV(a) has these decimals. -/
theorem coefficient_IVa_near_of {A : ℝ} (hA : IsOrderNineLimit (fun C g => IsSetIVa C g) A)
    (check : Budget.budgetCheck P Budget.provedBounds g δ ε₁ = true) (fits : R.Fits g δ)
    (nodes : NodeSum R g v ε₂) (total : ε₁ + ε₂ ≤ 1 / 10 ^ N) : |A - v| ≤ 1 / 10 ^ N :=
  Link.coefficient_IVa_iff.1 hA ▸ coefficientIVa_near_of check fits nodes total

end QED.FourLoop.SetFourA.Num

end
