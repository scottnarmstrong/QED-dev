/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.LoopParam
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Positive parametric majorants

A product of positive inverse denominators controls the corresponding positive Feynman
parameter kernel in the product measure. This lets the spatial power count use the original
line momenta, with no estimates on individual boundary faces.
-/

public section

open Complex MeasureTheory
open scoped Topology

namespace QED.ChainProof.SetELink

open QED.Integration.Feynman (simplexPoint simplexSet simplexComb
  simplexComb_eq_sum_simplexPoint simplexPoint_mem_stdSimplex isCompact_simplexSet
  measurableSet_simplexSet prod_inv_eq_factorial_mul_integral_simplex)

private theorem setE_positiveSimplexSum {m : ℕ} {a : Fin (m + 1) → ℝ}
    (ha : ∀ i, 0 < a i) {x : Fin m → ℝ} (hx : x ∈ simplexSet m) :
    0 < ∑ i, simplexPoint x i * a i := by
  obtain ⟨hn, hs⟩ := simplexPoint_mem_stdSimplex hx
  have hex : ∃ i, 0 < simplexPoint x i := by
    by_contra! h
    have hz : ∀ i, simplexPoint x i = 0 := fun i => le_antisymm (h i) (hn i)
    simp only [hz, Finset.sum_const_zero, zero_ne_one] at hs
  obtain ⟨i, hi⟩ := hex
  exact (mul_pos hi (ha i)).trans_le
    (Finset.single_le_sum (fun j _ => mul_nonneg (hn j) (ha j).le) (Finset.mem_univ i))

private theorem setE_positiveFeynman {m : ℕ} {a : Fin (m + 1) → ℝ} (ha : ∀ i, 0 < a i) :
    ∏ i, (a i)⁻¹ = (m.factorial : ℝ) *
      ∫ x in simplexSet m, ((∑ i, simplexPoint x i * a i) ^ (m + 1))⁻¹ := by
  let c : ℂ := -I
  have hc : c ≠ 0 := neg_ne_zero.mpr I_ne_zero
  have h := prod_inv_eq_factorial_mul_integral_simplex (a := fun i => (a i : ℂ) * c)
    (fun i => by simpa [c] using neg_lt_zero.mpr (ha i))
  have hden (x : Fin m → ℝ) :
      simplexComb (fun i => (a i : ℂ) * c) x = ((∑ i, simplexPoint x i * a i : ℝ) : ℂ) * c := by
    rw [simplexComb_eq_sum_simplexPoint, ofReal_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [ofReal_mul, mul_assoc]
  simp only [hden, mul_pow, mul_inv, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, inv_pow, integral_mul_const, ← mul_assoc] at h
  have h' := mul_right_cancel₀ (inv_ne_zero (pow_ne_zero (m + 1) hc)) h
  simp only [← ofReal_inv, ← ofReal_prod, ← ofReal_pow, ← ofReal_natCast] at h'
  rw [integral_complex_ofReal, ← ofReal_mul] at h'
  exact ofReal_injective h'

/-- Integrating a positive parameter kernel costs exactly the product of the inverse
denominators, divided by the simplex factorial. -/
theorem integrable_setE_positiveParamKernel {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {ν : Measure X} [SFinite ν] {m : ℕ}
    (d : Fin (m + 1) → X → ℝ) (n : X → ℝ)
    (hd : ∀ i, Continuous (d i)) (hn : Continuous n)
    (hdpos : ∀ i y, 0 < d i y) (hnpos : ∀ y, 0 ≤ n y)
    (hint : Integrable (fun y => n y * ∏ i, (d i y)⁻¹) ν) :
    Integrable (fun q : (Fin m → ℝ) × X => n q.2 *
      ((∑ i, simplexPoint q.1 i * d i q.2) ^ (m + 1))⁻¹)
        ((volume.restrict (simplexSet m)).prod ν) := by
  let f (q : (Fin m → ℝ) × X) : ℝ :=
    n q.2 * ((∑ i, simplexPoint q.1 i * d i q.2) ^ (m + 1))⁻¹
  have hcont : Continuous fun q : (Fin m → ℝ) × X => ∑ i, simplexPoint q.1 i * d i q.2 :=
    continuous_finsetSum _ fun i _ =>
      ((QED.Integration.TwoLoop.continuous_simplexPoint i).comp continuous_fst).mul
        ((hd i).comp continuous_snd)
  have hfm : Measurable f :=
    (hn.measurable.comp measurable_snd).mul (hcont.measurable.pow_const _).inv
  have hmeas : AEStronglyMeasurable f ((volume.restrict (simplexSet m)).prod ν) :=
    hfm.aestronglyMeasurable
  refine (integrable_prod_iff' hmeas).2 ⟨Filter.Eventually.of_forall fun y => ?_, ?_⟩
  · have hc : Continuous fun x => ∑ i, simplexPoint x i * d i y :=
      hcont.comp (continuous_id.prodMk continuous_const)
    apply ContinuousOn.integrableOn_compact (isCompact_simplexSet m)
    change ContinuousOn (fun x => n y * ((∑ i, simplexPoint x i * d i y) ^ (m + 1))⁻¹) _
    exact continuousOn_const.mul ((hc.continuousOn.pow _).inv₀ (fun x hx =>
      pow_ne_zero _ (setE_positiveSimplexSum (fun i => hdpos i y) hx).ne'))
  · refine (hint.const_mul ((m.factorial : ℝ)⁻¹)).congr (Filter.Eventually.of_forall fun y => ?_)
    have hf : n y * ∏ i, (d i y)⁻¹ = (m.factorial : ℝ) *
        ∫ x in simplexSet m, f (x, y) := by
      nth_rw 1 [setE_positiveFeynman (fun i => hdpos i y)]
      simp only [f, integral_const_mul]
      ring
    simp only [hf, ← mul_assoc, inv_mul_cancel₀ (by positivity : (m.factorial : ℝ) ≠ 0), one_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_simplexSet m)] with x hx
    exact (Real.norm_of_nonneg (mul_nonneg (hnpos y)
      (inv_nonneg.mpr (pow_nonneg (setE_positiveSimplexSum (fun i => hdpos i y) hx).le _)))).symm

end QED.ChainProof.SetELink

end
