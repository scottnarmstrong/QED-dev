/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TwoLoop.UnitXCloseCert
import Mathlib.Analysis.Complex.Norm

/-!
# Bounds for the dimension-polynomial coefficients of the crossed numerator

The monomial bounds from `QED/TwoLoop/UnitXCloseCert.lean` can be used uniformly
for coefficient polynomials in a complex dimension parameter of norm at most one.
-/

@[expose] public section

namespace QED.DimReg.CrossedBridge

open QED.TwoLoop.UnitXClose QED.TwoLoop.UnitXGraph

/-- A cubic polynomial coefficient and the group-coordinate exponents and certificates. -/
abbrev DimensionTerm := (Fin 4 → ℚ) × (Fin 5 → ℕ) × (Fin 5 → ℕ)

/-- Replace the dimension polynomial by the sum of its absolute coefficients. -/
def dimensionTermBound (t : DimensionTerm) : Term :=
  (∑ k, |t.1 k|, t.2)

/-- Evaluate a list of dimension-polynomial monomials. -/
noncomputable def evalDimensionTerms (L : List DimensionTerm) (e : ℂ) (z : Fin 5 → ℝ) : ℂ :=
  (L.map fun t => (∑ k : Fin 4, (t.1 k : ℂ) * e ^ k.val) *
    ∏ k, (z k : ℂ) ^ t.2.1 k).sum

theorem evalDimensionTerms_append (L₁ L₂ : List DimensionTerm) (e : ℂ) (z : Fin 5 → ℝ) :
    evalDimensionTerms (L₁ ++ L₂) e z =
      evalDimensionTerms L₁ e z + evalDimensionTerms L₂ e z := by
  simp only [evalDimensionTerms, List.map_append, List.sum_append]

private theorem norm_dimensionCoeff_le (t : DimensionTerm) {e : ℂ} (he : ‖e‖ ≤ 1) :
    ‖∑ k : Fin 4, (t.1 k : ℂ) * e ^ k.val‖ ≤ |((dimensionTermBound t).1 : ℝ)| := by
  unfold dimensionTermBound
  simp only [Rat.cast_abs, Rat.cast_sum]
  rw [abs_of_nonneg (Finset.sum_nonneg fun k _ => abs_nonneg ((t.1 k : ℚ) : ℝ))]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_pow, Complex.norm_ratCast]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) he)

private theorem norm_evalDimensionTerms_le {e : ℂ} (he : ‖e‖ ≤ 1) {z : Fin 5 → ℝ}
    (hz : ∀ k, 0 ≤ z k) (L : List DimensionTerm) :
    ‖evalDimensionTerms L e z‖ ≤ evalAbs (L.map dimensionTermBound) z := by
  induction L with
  | nil => simp [evalDimensionTerms, evalAbs]
  | cons t L ih =>
    simp only [evalDimensionTerms, evalAbs, List.map_cons, List.sum_cons] at ih ⊢
    refine (norm_add_le _ _).trans (add_le_add ?_ ih)
    rw [norm_mul, norm_prod]
    simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hz _)]
    exact mul_le_mul_of_nonneg_right (norm_dimensionCoeff_le t he)
      (Finset.prod_nonneg fun i _ => pow_nonneg (hz i) _)

/-- Certified dimension-polynomial monomials give a uniform bound on the central quotient. -/
theorem dimensionTerms_bound {A M c a b : ℝ} (hA : 0 < A) (hM : 0 < M) (hc : 0 < c)
    (ha : 0 < a) (hb : 0 < b) (hz1 : ∀ k, gz A M c a b k ≤ 1)
    (hsum : ∑ k, gz A M c a b k = 1) {N S m : ℕ} (hN : 0 < N) {certs : List Cert}
    {L : List DimensionTerm} (hL : (L.map dimensionTermBound).all (termOK N S m certs) = true)
    {e : ℂ} (he : ‖e‖ ≤ 1) :
    ‖evalDimensionTerms L e (gz A M c a b)‖ / (gXU A M c a b ^ 4 * gXEn A M c a b ^ m) ≤
      5 * absSum (L.map dimensionTermBound) *
        mono (gz A M c a b) (fun _ => -((S : ℝ) / N)) := by
  have hD : 0 ≤ gXU A M c a b ^ 4 * gXEn A M c a b ^ m := by
    have := gXU_pos hA hM hc ha hb
    have : 0 < gXEn A M c a b := by unfold gXEn; positivity
    positivity
  exact (div_le_div_of_nonneg_right
    (norm_evalDimensionTerms_le he (fun k => (gz_pos hA hM hc ha hb k).le) L) hD).trans
    (listBound hA hM hc ha hb hz1 hsum hN hL)

end QED.DimReg.CrossedBridge
