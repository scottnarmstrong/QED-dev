/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1FinB
public import QED.ThreeLoopE.SetEI1TabCorr
import QED.ThreeLoopE.SetEI1CorrValue
import Mathlib.Tactic.Ring

/-!
# The constants of the last step of `I1`

## Main results

* `QED.ThreeLoopE.i1H11`: `I1H11` for the tables `i1BTabWB3gt`, `i1BTabWB3lt` and the correction
  `i1TabCorr`.
-/

public section

namespace QED.ThreeLoopE

/-- **`I1H11`** for the tables `i1BTabWB3gt`, `i1BTabWB3lt` and the correction `i1TabCorr`, without
hypotheses. -/
theorem i1H11 : I1H11 i1BTabWB3gt i1BTabWB3lt i1BFinGt i1BFinLt i1TabCorr :=
  i1H11_of_corr (by rw [i1TabCorr_eq]; ring)

end QED.ThreeLoopE

end
