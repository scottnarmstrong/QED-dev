/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDTraceCovLabelEval
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Denominator bookkeeping for ordering 123 -/

public section

namespace QED.ThreeLoopD.SetDTrace

/-- On the regular locus the common-denominator form equals the sum of the three
insertion traces with their own denominator labels. -/
theorem sdCov123_eq_sum_insertions (k₁ k₂ L : Fin 4 → ℂ)
    (hD : ∀ i, sdTraceDen k₁ k₂ L i ≠ 0) :
    sdCovNumerator 0 k₁ k₂ L / sdCovDenominator 0 k₁ k₂ L =
      (sdTraceActiveSlots 0 |>.map fun j =>
        sdTraceInsertion 0 j k₁ k₂ L sdCovRestWeight *
          sdTraceEvalLabel (sdTraceDen k₁ k₂ L) (sdTraceInsertionLabel 0 j)).sum := by
  simp [sdCovNumerator, sdCovDenominator, sdTraceCombineInsertions, sdTraceActiveSlots,
    sdTraceLoopOrder, sdTraceLoopDenIndex, sdTraceInsertionLabel, sdTraceEvalLabel,
    Fin.prod_univ_succ]
  field_simp [hD]

end QED.ThreeLoopD.SetDTrace

end
