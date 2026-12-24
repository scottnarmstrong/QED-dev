/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPL4ValueI1
public import QED.ThreeLoopE.SetEI1Final
public import QED.ThreeLoopE.SetEI1LeadGt
public import QED.ThreeLoopE.SetEI1LeadLt
import Mathlib.Tactic.LinearCombination

/-!
# The last integral of side B of `I1`: finite parts and their sum

The tables `i1BTabWB3gt` and `i1BTabWB3lt` have the finite parts `i1BFinGt` and `i1BFinLt` over
`g ∈ (0, ∞)` with respect to `dg / g`, without hypotheses, and the sum of the two finite parts is
an explicit polynomial in `log 2`, `ζ(2)`, `ζ(3)`, `ζ(5)`, `Li₄(1/2)`.

## Main results

* `QED.ThreeLoopE.i1B_hasFP_gt`, `QED.ThreeLoopE.i1B_hasFP_lt`: the finite parts.
* `QED.ThreeLoopE.i1B_fin_add`: the sum of the values.
* `QED.ThreeLoopE.i1H11_of_corr`: `I1H11` for these tables, CONDITIONAL on the value of `corr`.
-/

@[expose] public section

open Real QED.Polylog QED.Polylog.HPL QED.Polylog.HPL4

namespace QED.ThreeLoopE

/-- **The finite part of `WB3gt` over `g`.** -/
theorem i1B_hasFP_gt : HasFP i1BTabWB3gt i1BFinGt :=
  i1B_hasFP_gt_of_lead fun j hj => match j, hj with
    | 0, _ => i1BLeadGt0_eq_zero
    | 1, _ => i1BLeadGt1_eq_zero
    | 2, _ => i1BLeadGt2_eq_zero

/-- **The finite part of `WB3lt` over `g`.** -/
theorem i1B_hasFP_lt : HasFP i1BTabWB3lt i1BFinLt :=
  i1B_hasFP_lt_of_lead fun j hj => match j, hj with
    | 0, _ => i1BLeadLt0_eq_zero
    | 1, _ => i1BLeadLt1_eq_zero
    | 2, _ => i1BLeadLt2_eq_zero

/-- **The sum of the finite parts of the two charts.** -/
theorem i1B_fin_add : i1BFinGt + i1BFinLt =
    -1 / 240 * log 2 ^ 5 + 1 / 3 * (π ^ 2 / 6) * log 2 ^ 3 + 1 / 12 * log 2 ^ 4 -
      61 / 80 * (π ^ 2 / 6) ^ 2 * log 2 + π ^ 2 / 6 * log 2 ^ 2 + 463 / 80 * (π ^ 2 / 6) ^ 2 +
      43 / 16 * (π ^ 2 / 6) * zeta3 + 9 / 2 * (π ^ 2 / 6) * log 2 - 9 / 8 * zeta3 * log 2 +
      9 / 8 * zeta3 - 283 / 16 * zeta5 + 2 * Li 4 (1 / 2) := by
  rw [← i1Words_eq, i1BFinGt, i1BFinLt, ← vEval_append,
    vEval_split i1BKap (V := i1BVTerms i1BVGt ++ i1BVTerms i1BVLt) (L := [
      (1 / 4, .d0, i1W5), (1 / 2, .d0, i1W4), (1 / 2, .d0, i1W3), (1, .d0, i1W2),
      (1 / 4, .d1, i1W3Z2), (1 / 2, .d1, i1WZ2), (1 / 2, .d2, i1WZ3), (1 / 40, .d3, i1WZ22),
      (-3 / 2, .d4, [(1, [])]), (-105 / 16, .d5, [(1, [])])]) (by decide +kernel)]
  have h : combEval (fun w => hpl4 w 1) [(1, [])] = 1 := by simp [combEval]
  simp only [splitVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, i1BKap,
    i1BConst, h]
  push_cast
  ring

/-- **`I1H11` for the tables `WB3gt`, `WB3lt`**, CONDITIONAL on the value of the correction
`corr`. -/
theorem i1H11_of_corr {corr : ℝ}
    (hc : corr = -(-1 / 240 * log 2 ^ 5 + 1 / 3 * (π ^ 2 / 6) * log 2 ^ 3 + 1 / 12 * log 2 ^ 4 -
      61 / 80 * (π ^ 2 / 6) ^ 2 * log 2 + π ^ 2 / 6 * log 2 ^ 2 + 463 / 80 * (π ^ 2 / 6) ^ 2 +
      51 / 16 * (π ^ 2 / 6) * zeta3 + 9 / 2 * (π ^ 2 / 6) * log 2 - 9 / 8 * zeta3 * log 2 +
      9 / 8 * zeta3 + 9 / 16 * zeta5 + 2 * Li 4 (1 / 2))) :
    I1H11 i1BTabWB3gt i1BTabWB3lt i1BFinGt i1BFinLt corr :=
  ⟨i1B_hasFP_gt, i1B_hasFP_lt, by rw [i1B_fin_add, hc, i1fZ2]; ring⟩

end QED.ThreeLoopE

end
