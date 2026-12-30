/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.Row

/-! # Adding certified variations of the scalar trace -/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478

/-- The successive comparisons of two trace values with their individual charges. -/
inductive TraceSteps : ℝ → ℝ → List ℚ → Prop where
  | stop (x : ℝ) : TraceSteps x x []
  | step {x y z : ℝ} {head : ℚ} {tail : List ℚ}
      (proof : |x - y| ≤ head) (rest : TraceSteps y z tail) : TraceSteps x z (head :: tail)

/-- The sum of consecutive variation bounds also bounds the two outer values. -/
theorem TraceSteps.bound {x z : ℝ} {costs : List ℚ} (h : TraceSteps x z costs) :
    |x - z| ≤ (costs.sum : ℚ) := by
  induction h with
  | stop x => simp
  | @step x y z q rest hq _ ht =>
    rw [List.sum_cons, Rat.cast_add]
    exact (abs_sub_le x y z).trans (add_le_add hq ht)

/-- Adjacent certified transports can be concatenated at their common value. -/
theorem TraceSteps.append {x y z : ℝ} {a b : List ℚ}
    (h : TraceSteps x y a) (k : TraceSteps y z b) : TraceSteps x z (a ++ b) := by
  induction h with
  | stop => exact k
  | step h _ ih => exact .step h (ih k)

end QED.FourLoop.GroupV.LegsGraded.Feed478
