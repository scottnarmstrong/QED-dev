/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.SymanzikIntegrability
import QED.Integration.TwoLoopParametricAlgebra

/-! # From logarithmic power bounds to integrability on the simplex -/

public section

open MeasureTheory Set
open QED.Integration.Feynman (simplexPoint simplexSet simplexPoint_mem_stdSimplex)

namespace QED.ChainProof.SetDWard

/-- Almost every parameter in the simplex has strictly positive barycentric coordinates. -/
theorem sd_simplexPoint_pos_ae {n : ℕ} (hn : 0 < n) :
    ∀ᵐ x ∂(volume.restrict (simplexSet n)), x ∈ simplexSet n ∧ ∀ i, 0 < simplexPoint x i := by
  have hne : ∀ᵐ x ∂(volume.restrict (simplexSet n)), ∀ i, simplexPoint x i ≠ 0 :=
    ae_mono Measure.restrict_le_self (QED.Integration.TwoLoop.ae_simplexPoint_ne_zero hn)
  filter_upwards [hne, ae_restrict_mem (QED.Integration.Feynman.measurableSet_simplexSet n)]
    with x hnx hx
  exact ⟨hx, fun i => lt_of_le_of_ne ((simplexPoint_mem_stdSimplex hx).1 i) (hnx i).symm⟩

/-- A logarithmic power estimate with a positive margin gives a Dirichlet-type
majorant on the simplex. The logarithmic weights can be relative to any
maximal barycentric coordinate. -/
theorem sd_integrableOn_of_simplex_log_bound {n : ℕ} (hn : 0 < n)
    (F : (Fin n → ℝ) → ℝ) (hF : AEStronglyMeasurable F (volume.restrict (simplexSet n)))
    {C σ : ℝ} (hC : 0 ≤ C) (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1)
    (hbound : ∀ x ∈ simplexSet n, (∀ i, 0 < simplexPoint x i) →
      ∀ j, (∀ i, simplexPoint x i ≤ simplexPoint x j) →
        ‖F x‖ ≤ C * Real.exp (σ * ∑ i, Real.log (simplexPoint x j / simplexPoint x i))) :
    IntegrableOn F (simplexSet n) := by
  have hi := (QED.Integration.TwoLoop.integrableOn_prod_simplexPoint_rpow
    (Finset.univ : Finset (Fin (n + 1))) hσ₀ hσ₁).const_mul C
  refine hi.mono' hF ?_
  filter_upwards [sd_simplexPoint_pos_ae hn] with x hx
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (n + 1)))
    (simplexPoint x) Finset.univ_nonempty
  have hj₁ : simplexPoint x j ≤ 1 := by
    have hsum := Finset.single_le_sum (f := simplexPoint x)
      (fun i _ => (simplexPoint_mem_stdSimplex hx.1).1 i) (Finset.mem_univ j)
    rwa [(simplexPoint_mem_stdSimplex hx.1).2] at hsum
  calc
    ‖F x‖ ≤ C * Real.exp (σ * ∑ i, Real.log (simplexPoint x j / simplexPoint x i)) :=
      hbound x hx.1 hx.2 j fun i => hj i (Finset.mem_univ i)
    _ ≤ C * Real.exp (∑ i, Real.log (simplexPoint x i) * (-σ)) := by
      apply mul_le_mul_of_nonneg_left _ hC
      rw [Real.exp_le_exp, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Real.log_div (hx.2 j).ne' (hx.2 i).ne', mul_sub]
      have h := mul_nonpos_of_nonneg_of_nonpos hσ₀ (Real.log_nonpos (hx.2 j).le hj₁)
      linarith only [h, mul_comm σ (Real.log (simplexPoint x i))]
    _ = _ := by
      rw [Real.exp_sum]
      congr 1
      exact Finset.prod_congr rfl fun i _ => (Real.rpow_def_of_pos (hx.2 i) _).symm

end QED.ChainProof.SetDWard

end
