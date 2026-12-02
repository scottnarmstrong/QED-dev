/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.FeynmanParameterGeneral
import QED.Integration.TwoLoopParametricAlgebra
import Mathlib.MeasureTheory.Integral.Prod

/-! # Positive Feynman denominators for the set (d) parametric bounds -/

public section

open MeasureTheory Set Complex Filter
open QED.Integration.Feynman

namespace QED.ChainProof.SetDWard

/-- A positive combination of the line denominators stays positive on the simplex. -/
theorem sd_positive_simplexDenom {n : ℕ} (a : Fin (n + 1) → ℝ) (ha : ∀ i, 0 < a i)
    {x : Fin n → ℝ} (hx : x ∈ simplexSet n) :
    0 < ∑ i, simplexPoint x i * a i := by
  obtain ⟨hz, hsum⟩ := simplexPoint_mem_stdSimplex hx
  obtain ⟨i, hi⟩ : ∃ i, 0 < simplexPoint x i := by
    by_contra! h
    have hz' (i : Fin (n + 1)) : simplexPoint x i = 0 := le_antisymm (h i) (hz i)
    simp [hz'] at hsum
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hz j) (ha j).le)
    ⟨i, Finset.mem_univ _, mul_pos hi (ha i)⟩

private theorem sd_integrableOn_positive_simplexDenom {n : ℕ}
    (a : Fin (n + 1) → ℝ) (ha : ∀ i, 0 < a i) :
    IntegrableOn (fun x => ((∑ i, simplexPoint x i * a i) ^ (n + 1))⁻¹) (simplexSet n) := by
  have hc : Continuous (fun x : Fin n → ℝ => (∑ i, simplexPoint x i * a i) ^ (n + 1)) := by
    simp only [Fin.sum_univ_castSucc, QED.Integration.TwoLoop.simplexPoint_castSucc,
      QED.Integration.TwoLoop.simplexPoint_last]
    fun_prop
  exact (hc.continuousOn.inv₀ fun _ hx =>
    pow_ne_zero _ (sd_positive_simplexDenom a ha hx).ne').integrableOn_compact
      (isCompact_simplexSet n)

/-- Real positive-denominator Feynman formula, obtained by a common phase rotation. -/
theorem sd_prod_inv_eq_simplex_of_pos {n : ℕ} (a : Fin (n + 1) → ℝ) (ha : ∀ i, 0 < a i) :
    ∏ i, (a i)⁻¹ = (n.factorial : ℝ) *
      ∫ x in simplexSet n, ((∑ i, simplexPoint x i * a i) ^ (n + 1))⁻¹ := by
  let b (i : Fin (n + 1)) := (a i : ℂ) * (-I)
  have hb (i : Fin (n + 1)) : (b i).im < 0 := by
    simpa [b, mul_im] using ha i
  have h := prod_inv_eq_factorial_mul_integral_simplex hb
  have hcomb (x : Fin n → ℝ) :
      simplexComb b x = ((∑ i, simplexPoint x i * a i : ℝ) : ℂ) * (-I) := by
    simp only [simplexComb_eq_sum_simplexPoint, b, ← mul_assoc, ofReal_sum, ofReal_mul,
      Finset.sum_mul]
  simp only [hcomb, b, mul_pow, mul_inv, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← inv_pow] at h
  rw [integral_mul_const, ← mul_assoc] at h
  have h' := mul_right_cancel₀ (pow_ne_zero (n + 1) (inv_ne_zero (neg_ne_zero.mpr I_ne_zero))) h
  apply Complex.ofReal_injective
  push_cast
  rw [← integral_complex_ofReal (μ := volume.restrict (simplexSet n))
    (f := fun x => ((∑ i, simplexPoint x i * a i) ^ (n + 1))⁻¹)]
  simpa only [ofReal_inv, ofReal_pow, inv_pow] using h'

/-- Transfer a positive product majorant to the product of simplex and loop measures. -/
theorem sd_integrable_positive_simplex_majorant {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [SFinite ν] {n : ℕ} (a : Fin (n + 1) → Y → ℝ) (N : Y → ℝ)
    (ha : ∀ i y, 0 < a i y) (hN : ∀ y, 0 ≤ N y)
    (hM : Measurable (fun z : (Fin n → ℝ) × Y =>
      N z.2 * ((∑ i, simplexPoint z.1 i * a i z.2) ^ (n + 1))⁻¹))
    (h : Integrable (fun y => N y * ∏ i, (a i y)⁻¹) ν) :
    Integrable (fun z : (Fin n → ℝ) × Y =>
      N z.2 * ((∑ i, simplexPoint z.1 i * a i z.2) ^ (n + 1))⁻¹)
        ((volume.restrict (simplexSet n)).prod ν) := by
  refine (integrable_prod_iff' hM.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · exact Eventually.of_forall fun y =>
      (sd_integrableOn_positive_simplexDenom (fun i => a i y) (fun i => ha i y)).const_mul (N y)
  have he (y : Y) : (∫ x in simplexSet n,
      ‖N y * ((∑ i, simplexPoint x i * a i y) ^ (n + 1))⁻¹‖) =
        ((n.factorial : ℝ)⁻¹) * (N y * ∏ i, (a i y)⁻¹) := by
    calc
      _ = N y * ∫ x in simplexSet n, ((∑ i, simplexPoint x i * a i y) ^ (n + 1))⁻¹ := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun (measurableSet_simplexSet n) fun x hx => ?_
        have hp := sd_positive_simplexDenom (fun i => a i y) (fun i => ha i y) hx
        rw [Real.norm_of_nonneg (mul_nonneg (hN y) (by positivity))]
      _ = _ := by
        rw [sd_prod_inv_eq_simplex_of_pos _ (fun i => ha i y)]
        have hn : (n.factorial : ℝ) ≠ 0 := by positivity
        field_simp
  simpa only [he] using h.const_mul ((n.factorial : ℝ)⁻¹)

end QED.ChainProof.SetDWard

end
