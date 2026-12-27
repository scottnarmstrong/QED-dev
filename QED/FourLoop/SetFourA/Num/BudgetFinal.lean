/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.BoundAll
public import QED.FourLoop.SetFourA.Num.BudgetCheck
import Mathlib.Tactic.NormNum

/-!
# The error of the finite sum from one computation

`provedBounds` contains the constants for which all bounds of the integrand are proved, as rational
numbers. `ruleError` proves `RuleError R g ε` for a grid `g` and rules `R` from the computation
`budgetCheck` with these constants and the defect of the rules, without other hypotheses.
-/

@[expose] public section

namespace QED.FourLoop.SetFourA.Num.Budget

/-- The proved constants. The parameter `√(16 / 5)` is replaced by a smaller rational number. -/
def provedBounds : Bounds where
  stripWidth := 151 / 100
  stripConst := 6 * 10 ^ 13
  coreEllipse := 9 / 4
  coreConst := 2 * 10 ^ 16
  longWidth := 151 / 100
  longConst := 15 * 10 ^ 16
  fullEllipse := 178885 / 100000
  panelEllipse := 2
  edgeConst := 10 ^ 19
  lowEnd := 0
  lowRate := 5
  lowConst := 1872365
  highEnd := 0
  highConst := 518096128

theorem provedBounds_weaker : Weaker provedBounds Bound.boundData where
  real := by norm_num [Bound.boundData]
  stripWidth := by norm_num [provedBounds, Bound.boundData]
  stripConst := by norm_num [provedBounds, Bound.boundData]
  coreEllipse := by norm_num [provedBounds, Bound.boundData]
  coreConst := by norm_num [provedBounds, Bound.boundData]
  longWidth := by norm_num [provedBounds, Bound.boundData]
  longConst := by norm_num [provedBounds, Bound.boundData]
  fullEllipse := by
    rw [provedBounds, Bound.boundData]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  panelEllipse := by norm_num [provedBounds, Bound.boundData]
  edgeConst := by norm_num [provedBounds, Bound.boundData]
  lowEnd := by norm_num [provedBounds, Bound.boundData]
  lowRate := by norm_num [provedBounds, Bound.boundData]
  lowConst := by norm_num [provedBounds, Bound.boundData]
  highEnd := by norm_num [provedBounds, Bound.boundData]
  highConst := by norm_num [provedBounds, Bound.boundData]

/-- **The error of the finite sum** is at most `ε`, by one computation. The computation is meant for
the kernel (`decide +kernel`); the number of binary places `P` does not matter for the truth. -/
theorem ruleError {P : ℕ} {g : Grid} {δ ε : ℚ} {R : RuleFamily}
    (check : budgetCheck P provedBounds g δ ε = true) (fits : R.Fits g δ) : RuleError R g ε :=
  rule_error_of_check check provedBounds_weaker Bound.analyticBounds_boundData fits

end QED.FourLoop.SetFourA.Num.Budget

end
