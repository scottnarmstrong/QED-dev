/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPhotonLimDCT
import QED.ChainProof.SetDWardParamEuclidean
import QED.Integration.LoopWickJoint

/-! # The inner loop integrals in set (d) photon limits -/

public section

open MeasureTheory Filter Matrix Complex MvPolynomial
open scoped Topology
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexPoint simplexSet simplexPoint_mem_stdSimplex)

namespace QED.ChainProof.SetDWard

private noncomputable def sdShiftedWickPoly {L : ℕ} (σ : Fin L → Fin 4 → ℝ)
    (P : MvPolynomial (Fin L × Fin 4) ℂ) : MvPolynomial (Fin L × Fin 4) ℂ :=
  eval₂Hom C (fun j => X j - C (σ j.1 j.2 : ℂ)) P

private theorem sd_shiftedWickPoly_degree {L : ℕ} (σ : Fin L → Fin 4 → ℝ)
    (P : MvPolynomial (Fin L × Fin 4) ℂ) :
    (sdShiftedWickPoly σ P).totalDegree ≤ P.totalDegree := by
  apply totalDegree_eval₂Hom_le_loopWick
  intro j
  rw [sub_eq_add_neg, ← map_neg C (σ j.1 j.2 : ℂ)]
  refine (totalDegree_add _ _).trans ?_
  rw [totalDegree_X, totalDegree_C, max_eq_left (Nat.zero_le _)]

private theorem sd_eval_shiftedWickPoly {L : ℕ} (σ : Fin L → Fin 4 → ℝ)
    (P : MvPolynomial (Fin L × Fin 4) ℂ) (z : Fin L × Fin 4 → ℂ) :
    eval z (sdShiftedWickPoly σ P) = eval (fun j => z j - (σ j.1 j.2 : ℂ)) P := by
  rw [sdShiftedWickPoly, map_eval₂Hom]
  have h : (eval z).comp C = RingHom.id ℂ := by ext a; simp
  rw [h]
  simp only [map_sub, eval_X, eval_C]
  rfl

/-- At fixed simplex coordinates, the degree condition gives absolute integrability of the
unsymmetrized kernel whenever the quadratic form and the real remainder are positive. -/
theorem sd_integrable_wickKernel_slice {L n : ℕ}
    (a : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (M : Fin (n + 1) → ℝ) (P : MvPolynomial (Fin L × Fin 4) ℂ) {x : Fin n → ℝ}
    (hx : x ∈ simplexSet n) (hA : (symanzikMatrix a (simplexPoint x)).PosDef)
    (hV : 0 < symanzikV a p M (simplexPoint x)) (hdeg : P.totalDegree + 4 * L < 2 * (n + 1)) :
    Integrable (euclNumeratorKernelLoopParam a p M P 0 x) := by
  let V := symanzikV a p M (simplexPoint x)
  let A := symanzikMatrix a (simplexPoint x)
  let S := sdShiftedWickPoly (loopParamShift a p x) P
  have hw : (-(V : ℂ) * I).im < 0 := by
    simpa only [neg_mul, neg_im, mul_im, ofReal_re, ofReal_im, I_im, I_re,
      mul_zero, mul_one, add_zero, neg_lt_zero] using hV
  have hS : S.totalDegree ≤ P.totalDegree := sd_shiftedWickPoly_degree (loopParamShift a p x) P
  have hint := integrable_wickArg_mul_inv_euclQuad_pow_loopWick (n := n + 1) hA hw S
    (by omega)
  refine hint.mono ((sd_measurable_euclNumeratorKernel a p M P 0).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
  refine Eventually.of_forall fun ℓ => ?_
  have hQ : 0 ≤ euclQuad A ℓ := by
    rw [sd_euclQuad_eq_weighted_lineSquares]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg ((simplexPoint_mem_stdSimplex hx).1 i) (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have he : ‖(euclQuad A ℓ : ℂ) + -(V : ℂ) * I‖ ≤ euclQuad A ℓ + V := by
    apply (norm_add_le _ _).trans_eq
    simp only [norm_mul, norm_neg, norm_real, norm_I, mul_one,
      Real.norm_of_nonneg hQ, Real.norm_of_nonneg (show 0 ≤ V from hV.le)]
  have hqv : 0 < euclQuad A ℓ + V := add_pos_of_nonneg_of_pos hQ hV
  have hc : 0 < ‖(euclQuad A ℓ : ℂ) + -(V : ℂ) * I‖ := by
    apply norm_pos_iff.mpr
    intro hh
    have him := congrArg Complex.im hh
    simp only [add_im, ofReal_im, zero_add, zero_im] at him
    exact (ne_of_lt hw) him
  change ‖euclNumeratorKernelLoopParam a p M P 0 x ℓ‖ ≤
    ‖eval (wickArg ℓ) S * ((((euclQuad A ℓ : ℝ) : ℂ) + -(V : ℂ) * I) ^ (n + 1))⁻¹‖
  simp only [euclNumeratorKernelLoopParam, S, sd_eval_shiftedWickPoly, ofReal_zero, zero_mul,
    sub_zero, norm_mul, norm_inv, norm_pow]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [← ofReal_add, norm_real, Real.norm_of_nonneg hqv.le]
  exact inv_anti₀ (pow_pos hc _) (pow_le_pow_left₀ hc.le he _)

/-- Rewrite the iterated Feynman value as a product-measure integral of the even kernel. -/
theorem sd_pvL_eq_integral_evenWick {L n : ℕ}
    (a : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (M : Fin (n + 1) → ℝ) (P : MvPolynomial (Fin L × Fin 4) ℂ)
    (hspan : ∀ y : Fin L → ℝ, (∀ i, ∑ s, a i s * y s = 0) → y = 0)
    (hV : ∀ᵐ x ∂(volume.restrict (simplexSet n)), 0 < symanzikV a p M (simplexPoint x))
    (hdeg : P.totalDegree + 4 * L < 2 * (n + 1))
    (hInt : Integrable (fun z : (Fin n → ℝ) × (Fin L → Fin 4 → ℝ) =>
      sdEvenWickKernel a p M P z.1 z.2)
      ((volume.restrict (simplexSet n)).prod volume)) :
    pvL a p M P = ((n.factorial : ℂ) * I ^ L) *
      ∫ z, sdEvenWickKernel a p M P z.1 z.2 ∂((volume.restrict (simplexSet n)).prod volume) := by
  have hs : ∀ᵐ x ∂(volume.restrict (simplexSet n)),
      Integrable (euclNumeratorKernelLoopParam a p M P 0 x) := by
    filter_upwards [hV, ae_posDef_loopParam a hspan] with x hx hA
    exact sd_integrable_wickKernel_slice a p M P hA.1 hA.2 hx hdeg
  rw [sd_pvL_eq_evenWick a p M P hs, integral_const_mul, integral_prod _ hInt, mul_assoc]

private theorem sd_ae_pos_completed_denominator {L n : ℕ}
    (a : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ) (M₀ : Fin (n + 1) → ℝ)
    (hV : ∀ᵐ x ∂(volume.restrict (simplexSet n)), 0 < symanzikV a p M₀ (simplexPoint x)) :
    ∀ᵐ z : (Fin n → ℝ) × (Fin L → Fin 4 → ℝ) ∂((volume.restrict (simplexSet n)).prod volume),
      0 < euclQuad (symanzikMatrix a (simplexPoint z.1)) z.2 +
        symanzikV a p M₀ (simplexPoint z.1) := by
  have hS : ∀ᵐ x ∂(volume.restrict (simplexSet n)), x ∈ simplexSet n :=
    ae_restrict_mem (QED.Integration.Feynman.measurableSet_simplexSet n)
  have h : ∀ᵐ z : (Fin n → ℝ) × (Fin L → Fin 4 → ℝ)
      ∂((volume.restrict (simplexSet n)).prod volume),
      z.1 ∈ simplexSet n ∧ 0 < symanzikV a p M₀ (simplexPoint z.1) :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (hS.and hV)
  filter_upwards [h] with z hz
  rw [sd_euclQuad_eq_weighted_lineSquares]
  exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ =>
    mul_nonneg ((simplexPoint_mem_stdSimplex hz.1).1 i)
      (Finset.sum_nonneg fun j _ => sq_nonneg _)) hz.2

private theorem sd_pvL_eq_integral_evenWick_mass_ge {L n : ℕ}
    (a : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (M₀ M : Fin (n + 1) → ℝ) (P : MvPolynomial (Fin L × Fin 4) ℂ)
    (hspan : ∀ y : Fin L → ℝ, (∀ i, ∑ s, a i s * y s = 0) → y = 0)
    (hV : ∀ᵐ x ∂(volume.restrict (simplexSet n)), 0 < symanzikV a p M₀ (simplexPoint x))
    (hdeg : P.totalDegree + 4 * L < 2 * (n + 1))
    (hInt : Integrable (fun z : (Fin n → ℝ) × (Fin L → Fin 4 → ℝ) =>
      sdEvenWickKernel a p M₀ P z.1 z.2)
      ((volume.restrict (simplexSet n)).prod volume))
    (hM : ∀ i, M₀ i ^ 2 ≤ M i ^ 2) :
    pvL a p M P = ((n.factorial : ℂ) * I ^ L) *
      ∫ z, sdEvenWickKernel a p M P z.1 z.2 ∂((volume.restrict (simplexSet n)).prod volume) := by
  refine sd_pvL_eq_integral_evenWick a p M P hspan ?_ hdeg
    (sd_integrable_evenWickKernel_mass_ge a p M₀ M P hM
      (sd_ae_pos_completed_denominator a p M₀ hV) hInt)
  filter_upwards [hV, ae_restrict_mem (QED.Integration.Feynman.measurableSet_simplexSet n)]
    with x hx hS
  rw [sd_symanzikV_mass_add a p M₀ M]
  exact add_pos_of_pos_of_nonneg hx (Finset.sum_nonneg fun i _ =>
    mul_nonneg ((simplexPoint_mem_stdSimplex hS).1 i) (sub_nonneg.mpr (hM i)))

/-- The regulator-free parametric value converges to the value at the reference masses
under a joint integrable bound for the centered kernels. -/
theorem sd_tendsto_pvL_mass_nhds {L n : ℕ} {ι : Type*}
    (l : Filter ι) [l.IsCountablyGenerated]
    (a : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (M₀ : Fin (n + 1) → ℝ) (M : ι → Fin (n + 1) → ℝ)
    (P : MvPolynomial (Fin L × Fin 4) ℂ)
    (hspan : ∀ y : Fin L → ℝ, (∀ i, ∑ s, a i s * y s = 0) → y = 0)
    (hV : ∀ᵐ x ∂(volume.restrict (simplexSet n)), 0 < symanzikV a p M₀ (simplexPoint x))
    (hdeg : P.totalDegree + 4 * L < 2 * (n + 1))
    (hInt : Integrable (fun z : (Fin n → ℝ) × (Fin L → Fin 4 → ℝ) =>
      sdEvenWickKernel a p M₀ P z.1 z.2)
      ((volume.restrict (simplexSet n)).prod volume))
    (hM : ∀ᶠ r in l, ∀ i, M₀ i ^ 2 ≤ M r i ^ 2)
    (hLim : ∀ i, Tendsto (fun r => M r i) l (𝓝 (M₀ i))) :
    Tendsto (fun r => pvL a p (M r) P) l (𝓝 (pvL a p M₀ P)) := by
  have hpos := sd_ae_pos_completed_denominator a p M₀ hV
  have hh := sd_tendsto_integral_evenWickKernel l a p M₀ M P
    (fun z => sdEvenWickKernel a p M₀ P z.1 z.2) hM hpos hInt (by
      filter_upwards [hpos] with z hz
      exact sd_tendsto_evenWickKernel_mass_nhds a p M₀ M P z.1 z.2 hLim hz)
  rw [sd_pvL_eq_integral_evenWick a p M₀ P hspan hV hdeg hInt]
  refine (hh.const_mul _).congr' (hM.mono fun r hr => ?_)
  exact (sd_pvL_eq_integral_evenWick_mass_ge a p M₀ (M r) P hspan hV hdeg hInt hr).symm

/-- An almost-everywhere divergent remainder makes the parametric value tend to zero
under a joint integrable bound for the centered kernels. -/
theorem sd_tendsto_pvL_mass_atTop {L n : ℕ} {ι : Type*}
    (l : Filter ι) [l.IsCountablyGenerated]
    (a : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (M₀ : Fin (n + 1) → ℝ) (M : ι → Fin (n + 1) → ℝ)
    (P : MvPolynomial (Fin L × Fin 4) ℂ)
    (hspan : ∀ y : Fin L → ℝ, (∀ i, ∑ s, a i s * y s = 0) → y = 0)
    (hV : ∀ᵐ x ∂(volume.restrict (simplexSet n)), 0 < symanzikV a p M₀ (simplexPoint x))
    (hdeg : P.totalDegree + 4 * L < 2 * (n + 1))
    (hInt : Integrable (fun z : (Fin n → ℝ) × (Fin L → Fin 4 → ℝ) =>
      sdEvenWickKernel a p M₀ P z.1 z.2)
      ((volume.restrict (simplexSet n)).prod volume))
    (hM : ∀ᶠ r in l, ∀ i, M₀ i ^ 2 ≤ M r i ^ 2)
    (hLim : ∀ᵐ x ∂(volume.restrict (simplexSet n)),
      Tendsto (fun r => symanzikV a p (M r) (simplexPoint x)) l atTop) :
    Tendsto (fun r => pvL a p (M r) P) l (𝓝 0) := by
  have hpos := sd_ae_pos_completed_denominator a p M₀ hV
  have hp : ∀ᵐ z : (Fin n → ℝ) × (Fin L → Fin 4 → ℝ)
      ∂((volume.restrict (simplexSet n)).prod volume),
      Tendsto (fun r => symanzikV a p (M r) (simplexPoint z.1)) l atTop :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hLim
  have hh := sd_tendsto_integral_evenWickKernel l a p M₀ M P (fun _ => 0)
    hM hpos hInt (by
      filter_upwards [hp] with z hz
      exact sd_tendsto_evenWickKernel_mass_atTop a p M P z.1 z.2 hz)
  simp only [integral_zero] at hh
  have hs := hh.const_mul ((n.factorial : ℂ) * I ^ L)
  rw [mul_zero] at hs
  refine hs.congr' (hM.mono fun r hr => ?_)
  exact (sd_pvL_eq_integral_evenWick_mass_ge a p M₀ (M r) P hspan hV hdeg hInt hr).symm

end QED.ChainProof.SetDWard

end
