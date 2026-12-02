/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDTraceCov123Den
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Denominator bookkeeping across the six closed-loop orderings -/

public section

namespace QED.ThreeLoopD.SetDTrace

/-- On the regular locus the common-denominator form equals the sum over active slots. -/
theorem sdCov_eq_sum_insertions (σ : Fin 6) (k₁ k₂ L : Fin 4 → ℂ)
    (hD : ∀ i, sdTraceDen k₁ k₂ L i ≠ 0) :
    sdCovNumerator σ k₁ k₂ L / sdCovDenominator σ k₁ k₂ L =
      (sdTraceActiveSlots σ |>.map fun j =>
        sdTraceInsertion σ j k₁ k₂ L sdCovRestWeight *
          sdTraceEvalLabel (sdTraceDen k₁ k₂ L) (sdTraceInsertionLabel σ j)).sum := by
  fin_cases σ <;>
    simp [sdCovNumerator, sdCovDenominator, sdTraceCombineInsertions, sdTraceActiveSlots,
      sdTraceLoopOrder, sdTraceLoopDenIndex, sdTraceInsertionLabel, sdTraceEvalLabel,
      Fin.prod_univ_succ] <;> field_simp [hD]

end QED.ThreeLoopD.SetDTrace

end
