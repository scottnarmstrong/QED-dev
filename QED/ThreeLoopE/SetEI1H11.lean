/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPL4ValueI1
public import QED.ThreeLoopE.SetEI1Final
public import QED.ThreeLoopE.SetEI1TabCorr
import QED.ThreeLoopE.SetEI1CorrValue
import Mathlib.Tactic.Ring

/-!
# The constants of the last step of `I1`

## Main results

* `QED.ThreeLoopE.i1H11_of_words`: `I1H11` with `corr = i1TabCorr`, CONDITIONAL on the finite
  parts of the tables `WB3gt`, `WB3lt` and on the expression of their sum in words at `1`.
-/

public section

open Real QED.Polylog QED.Polylog.HPL4

namespace QED.ThreeLoopE

/-- **`I1H11` for the correction `i1TabCorr`**, CONDITIONAL on the two finite parts and on their
sum as the combination of words of `QED.Polylog.HPL4.i1Words_eq`. -/
theorem i1H11_of_words {WB3gt WB3lt : ℝ → ℝ} {bGt bLt : ℝ} (hgt : HasFP WB3gt bGt)
    (hlt : HasFP WB3lt bLt) (hw : bGt + bLt =
        1 / 4 * combEval (fun w => hpl4 w 1) i1W5 + 1 / 2 * combEval (fun w => hpl4 w 1) i1W4 +
          1 / 2 * combEval (fun w => hpl4 w 1) i1W3 + combEval (fun w => hpl4 w 1) i1W2 +
          π ^ 2 / 6 * (1 / 4 * combEval (fun w => hpl4 w 1) i1W3Z2 +
            1 / 2 * combEval (fun w => hpl4 w 1) i1WZ2) +
          zeta3 * (1 / 2 * combEval (fun w => hpl4 w 1) i1WZ3) +
          (π ^ 2 / 6) ^ 2 * (1 / 40 * combEval (fun w => hpl4 w 1) i1WZ22) -
          3 / 2 * (π ^ 2 / 6 * zeta3) - 105 / 16 * zeta5) :
    I1H11 WB3gt WB3lt bGt bLt i1TabCorr :=
  ⟨hgt, hlt, by rw [hw, i1Words_eq, i1TabCorr_eq, i1fZ2]; ring⟩

end QED.ThreeLoopE

end
