/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDTraceCovLabelEval
public import QED.ThreeLoopE.SetETraceNumerator

/-! # Evaluation of set (e) labels in the two metric conventions -/

public section

namespace QED.ThreeLoopE.SetETrace

open QED.ThreeLoopD.SetDTrace

/-- Evaluate a label directly on its mostly-plus denominators. -/
@[expose] noncomputable def seTraceEvalLabel (D : Fin 9 → ℂ) (l : List ℤ) : ℂ :=
  sdTraceEvalLabel D l

/-- Evaluate a Kira label from mostly-plus denominators. Each Kira denominator
is the negative of its model counterpart. -/
@[expose] noncomputable def seTraceEvalKiraLabel (D : Fin 9 → ℂ) (l : List ℤ) : ℂ :=
  seTraceEvalLabel (fun i => -D i) l

/-- Changing metric conventions changes each Laurent monomial by the
product of the signs at its nine exponents. -/
theorem seTraceEvalKiraLabel_eq (D : Fin 9 → ℂ) (l : List ℤ) :
    seTraceEvalKiraLabel D l =
      (∏ i : Fin 9, (-1 : ℂ) ^ (-(l.getD i.val 0))) * seTraceEvalLabel D l := by
  unfold seTraceEvalKiraLabel seTraceEvalLabel sdTraceEvalLabel
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← mul_zpow, neg_one_mul]

/-- The nonvanishing hypothesis on the nine family denominators suffices
for the common denominator of every insertion. -/
theorem seCovDenominator_ne_zero (fam : Fin 10) (j : Fin 5) (k₁ k₂ k₃ : Fin 4 → ℂ)
    (hD : ∀ i, seTraceDen fam k₁ k₂ k₃ i ≠ 0) :
    seCovDenominator fam j k₁ k₂ k₃ ≠ 0 := by
  unfold seCovDenominator
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hD 0) (hD 1)) (hD 2))
    (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr (fun _ _ => hD _)))

end QED.ThreeLoopE.SetETrace
