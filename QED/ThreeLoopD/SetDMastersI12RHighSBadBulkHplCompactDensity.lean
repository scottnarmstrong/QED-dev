/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadBulkHplCompactCore
public import QED.ThreeLoopD.SetDMastersI12RHighSBadBulkHplDensity

/-!
# Set (d), master I₁₂: bulk density with the core collected

The collected core keeps the comparison with the partial fractions
small. The outer convolution still uses the three analytic
hypergeometric coefficients.
-/

public section

open Set QED.Polylog.HPL

namespace QED.ThreeLoopD

/-- Rational HPL bulk density using the collected core. -/
@[expose] def i12HSBadBulkCompactDensity (n : ℕ) : List I12HSBadHplTerm :=
  i12HSBadHplProduct [⟨8, 0, 0, 0, -3, -2, -2, []⟩]
    (i12HSBadHplSumTerms n fun i =>
      i12HSBadHplProduct (i12HSBadBulkUTerms i) (i12HSBadBulkCompactT (n - i)))

theorem i12HSBadBulkCompactDensity_eval {n : ℕ} (hn : n < 4)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (i12HSBadBulkCompactDensity n) x = i12HSBadBulkScaleDensity n x := by
  have hq : i12HSBadKUnit x = (1 - x) * (1 + x) := by unfold i12HSBadKUnit; ring
  have hR : (⟨8, 0, 0, 0, -3, -2, -2, []⟩ : I12HSBadHplTerm).eval x =
      i12HSBadBulkRational x := by
    simp [I12HSBadHplTerm.eval, I12HSBadHplTerm.constant, i12HSBadBulkRational,
      hq, mul_pow, div_eq_mul_inv]
    ring
  rw [i12HSBadBulkCompactDensity, i12HSBadHplEval_product _ _ hx, i12HSBadHplEval_single, hR,
    i12HSBadHplEval_sumTerms, i12HSBadBulkScaleDensity]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [i12HSBadHplEval_product _ _ hx, i12HSBadBulkUTerms_eval i hx,
    i12HSBadBulkCompactT_eval (show n - i < 4 by omega) hx]

end QED.ThreeLoopD
