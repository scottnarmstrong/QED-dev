/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cDom
import QED.ThreeLoopE.SetEF3cFacts

/-!
# The domination theorem for f3c

`cSub_dominated`: the subtracted density of f3c, with the forest `{1, P, Q}` and the exact powers
of the dimension in every term, is bounded on the positive orthant by one integrable function for
all complex `d` with `‖d - 4‖ ≤ 1 / 48`. In particular it is integrable for these `d`.
-/

public section

open MeasureTheory

namespace QED.ThreeLoopE.SetEF3c

open SetESep

/-- **The subtracted density of f3c is dominated**, uniformly for `‖d - 4‖ ≤ 1 / 48`. -/
theorem cSub_dominated :
    SepDom volume {α : Fin 8 → ℝ | ∀ i, 0 < α i} (Metric.closedBall 4 (1 / 48)) cSub :=
  cSub_dominated_of_facts cNum_facts cNumSwap_facts

/-- The subtracted density of f3c is integrable near dimension four. -/
theorem cSub_integrableOn {d : ℂ} (hd : d ∈ Metric.closedBall (4 : ℂ) (1 / 48)) :
    IntegrableOn (cSub d) {α : Fin 8 → ℝ | ∀ i, 0 < α i} := by
  obtain ⟨g, hg, b⟩ := cSub_dominated
  exact Integrable.mono' hg (measurable_cSub d).aestronglyMeasurable
    ((ae_restrict_iff' SetEOv.measurableSet_ovOrth).2 (Filter.Eventually.of_forall (b d hd)))

end QED.ThreeLoopE.SetEF3c
