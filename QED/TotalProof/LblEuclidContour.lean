/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblEuclidShift
import QED.ChainProof.SetDWardParamFeynman
import QED.Integration.TwoLoopParametricAlgebra
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# The Euclidean contour of the parametric integrals at rest

`pvL` with lines of real offset energy is an absolutely convergent Euclidean integral over the
product of the lines `lineE`.
-/

public section

open MeasureTheory Set Matrix Complex MvPolynomial Filter
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.ChainProof.SetDWard
open QED.Integration.Feynman

namespace QED.TotalProof.Lbl

/-- The Feynman formula for denominators in the open right half plane. -/
theorem lbl_prod_inv_eq_simplex {n : ℕ} (a : Fin (n + 1) → ℂ) (ha : ∀ i, 0 < (a i).re) :
    ∏ i, (a i)⁻¹ = (n.factorial : ℂ) *
      ∫ x in simplexSet n, ((∑ i, (simplexPoint x i : ℂ) * a i) ^ (n + 1))⁻¹ := by
  have h := prod_inv_eq_factorial_mul_integral_simplex (a := fun i => a i * -I)
    (fun i => by simpa using ha i)
  have hcomb (x : Fin n → ℝ) :
      simplexComb (fun i => a i * -I) x = (∑ i, (simplexPoint x i : ℂ) * a i) * -I := by
    simp only [simplexComb_eq_sum_simplexPoint, ← mul_assoc, Finset.sum_mul]
  simp only [hcomb, mul_pow, mul_inv, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← inv_pow] at h
  rw [integral_mul_const, ← mul_assoc] at h
  simpa only [inv_pow] using
    mul_right_cancel₀ (pow_ne_zero (n + 1) (inv_ne_zero (neg_ne_zero.mpr I_ne_zero))) h

variable {L n : ℕ}

private theorem ae_linear_ne_zero (c : Fin L → ℝ) (hc : ∃ s, c s ≠ 0) :
    ∀ᵐ ℓ : Fin L → Fin 4 → ℝ, ∑ s, c s * ℓ s 0 ≠ 0 := by
  let f : (Fin L → Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun ℓ => ∑ s, c s * ℓ s 0
      map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring }
  have hf : LinearMap.ker f ≠ ⊤ := by
    obtain ⟨s, hs⟩ := hc
    intro h
    have h1 : f (fun t _ => if t = s then 1 else 0) = 0 := by
      rw [← LinearMap.mem_ker, h]; trivial
    simp [f] at h1
    exact hs h1
  have h := Measure.addHaar_submodule (volume : Measure (Fin L → Fin 4 → ℝ)) _ hf
  rw [ae_iff]
  convert h using 2
  ext ℓ
  simp [f]

private theorem ae_lineE_re_pos (a : Fin (n + 1) → Fin L → ℝ) (e M : Fin (n + 1) → ℝ)
    (hM : ∀ i, e i ^ 2 ≤ M i ^ 2) (ha : ∀ i, e i ^ 2 = M i ^ 2 → ∃ s, a i s ≠ 0) :
    ∀ᵐ ℓ : Fin L → Fin 4 → ℝ, ∀ i, 0 < (lineE a e M i ℓ).re := by
  rw [ae_all_iff]
  intro i
  rcases (hM i).lt_or_eq with h | h
  · refine Eventually.of_forall fun ℓ => ?_
    rw [lineE_re]
    exact add_pos_of_nonneg_of_pos (sqE_nonneg _) (sub_pos.mpr h)
  · filter_upwards [ae_linear_ne_zero (a i) (ha i h)] with ℓ hℓ
    rw [lineE_re, h, sub_self, add_zero]
    have h2 := sq_pos_of_ne_zero hℓ
    unfold sqE
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨0, Finset.mem_univ _, h2⟩

private theorem ae_simplexPoint_pos (n : ℕ) :
    ∀ᵐ x ∂(volume.restrict (simplexSet n)), ∀ i, 0 < simplexPoint x i := by
  rw [ae_restrict_iff' (measurableSet_simplexSet n)]
  have hne : ∀ᵐ x : Fin n → ℝ, ∀ i, simplexPoint x i ≠ 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Eventually.of_forall fun x i => by
        have h : simplexPoint x i = 1 := by
          simpa [Fin.eq_zero i] using QED.Integration.TwoLoop.sum_simplexPoint x
        rw [h]
        exact one_ne_zero
    · exact QED.Integration.TwoLoop.ae_simplexPoint_ne_zero hn
  filter_upwards [hne] with x hx hxS i
  exact lt_of_le_of_ne ((simplexPoint_mem_stdSimplex hxS).1 i) (hx i).symm

/-- `pvL` with lines at rest as an absolutely convergent Euclidean integral. -/
theorem partContour : PartContour := by
  intro L n a e M P hdeg hspan hM hM' ha hI
  let N (ℓ : Fin L → Fin 4 → ℝ) := eval (wickArg ℓ) P
  let D (x : Fin n → ℝ) (ℓ : Fin L → Fin 4 → ℝ) := ∑ i, (simplexPoint x i : ℂ) * lineE a e M i ℓ
  let d (i : Fin (n + 1)) (ℓ : Fin L → Fin 4 → ℝ) : ℝ :=
    if 0 < (lineE a e M i ℓ).re then (lineE a e M i ℓ).re else 1
  have hd (i ℓ) : 0 < d i ℓ := by
    simp only [d]; split_ifs with h
    exacts [h, one_pos]
  have hpos := ae_lineE_re_pos a e M hM ha
  have hW : Continuous fun ℓ : Fin L → Fin 4 → ℝ => wickArg ℓ := by
    refine continuous_pi fun j => ?_
    by_cases hj : j.2 = 0 <;> simp only [wickArg, hj, ite_true, ite_false] <;> fun_prop
  have hN : Measurable N := ((MvPolynomial.continuous_eval P).comp hW).measurable
  have hl (i) := measurable_lineE a e M i
  have hdm (i) : Measurable (d i) :=
    Measurable.ite (measurableSet_lt measurable_const (measurable_re.comp (hl i)))
      (measurable_re.comp (hl i)) measurable_const
  have hs (i : Fin (n + 1)) : Measurable fun x : Fin n → ℝ => simplexPoint x i :=
    (QED.Integration.TwoLoop.continuous_simplexPoint i).measurable
  have hDm : Measurable fun q : (Fin n → ℝ) × (Fin L → Fin 4 → ℝ) => D q.1 q.2 :=
    Finset.measurable_sum _ fun i _ =>
      (continuous_ofReal.measurable.comp ((hs i).comp measurable_fst)).mul
        ((hl i).comp measurable_snd)
  have hF : Integrable fun ℓ => N ℓ * ∏ i, (lineE a e M i ℓ)⁻¹ := by
    refine hI.mono' (hN.mul (Finset.measurable_prod _ fun i _ => (hl i).inv)).aestronglyMeasurable
      ?_
    filter_upwards [hpos] with ℓ hℓ
    rw [norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_)
      (norm_nonneg _)
    rw [norm_inv]
    exact inv_anti₀ (hℓ i) (re_le_norm _)
  have hG : Integrable (fun q : (Fin n → ℝ) × (Fin L → Fin 4 → ℝ) =>
      ‖N q.2‖ * ((∑ i, simplexPoint q.1 i * d i q.2) ^ (n + 1))⁻¹)
      ((volume.restrict (simplexSet n)).prod volume) := by
    refine sd_integrable_positive_simplex_majorant volume d (fun ℓ => ‖N ℓ‖) hd
      (fun _ => norm_nonneg _) ?_ ?_
    · exact (hN.comp measurable_snd).norm.mul ((Finset.measurable_sum _ fun i _ =>
        ((hs i).comp measurable_fst).mul ((hdm i).comp measurable_snd)).pow_const _).inv
    · refine hI.congr ?_
      filter_upwards [hpos] with ℓ hℓ
      simp only [d, hℓ, ite_true, N]
  have hre (x : Fin n → ℝ) {ℓ : Fin L → Fin 4 → ℝ} (hℓ : ∀ i, 0 < (lineE a e M i ℓ).re) :
      ∑ i, simplexPoint x i * d i ℓ = (D x ℓ).re := by
    simp only [D, d, hℓ, ite_true, re_sum, re_ofReal_mul]
  have hK : Integrable (fun q : (Fin n → ℝ) × (Fin L → Fin 4 → ℝ) =>
      N q.2 * (D q.1 q.2 ^ (n + 1))⁻¹) ((volume.restrict (simplexSet n)).prod volume) := by
    refine hG.mono' ((hN.comp measurable_snd).mul (hDm.pow_const _).inv).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (measurableSet_simplexSet n)),
      Measure.quasiMeasurePreserving_snd.ae hpos] with q hq hℓ
    have hp := sd_positive_simplexDenom (fun i => d i q.2) (fun i => hd i q.2) hq
    simp only [hre q.1 hℓ] at hp ⊢
    rw [norm_mul, norm_inv, norm_pow]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hp _)
      (pow_le_pow_left₀ hp.le (re_le_norm _) _)) (norm_nonneg _)
  refine ⟨hF, ?_⟩
  have hslice : ∀ᵐ x ∂(volume.restrict (simplexSet n)),
      I ^ L * ∫ ℓ, euclNumeratorKernelLoopParam a (restOffset e) M P 0 x ℓ =
        I ^ L * ∫ ℓ, N ℓ * (D x ℓ ^ (n + 1))⁻¹ := by
    filter_upwards [ae_posDef_loopParam a hspan, ae_simplexPoint_pos n, hG.prod_right_ae]
      with x hx hx' hGx
    refine congrArg _ (lbl_slice_shift a e M P hdeg hM hM' hx.1 hx' hx.2 ?_).symm
    refine hGx.congr ?_
    filter_upwards [hpos] with ℓ hℓ
    simp only [d, hℓ, ite_true, N]
  change (n.factorial : ℂ) * ∫ x in simplexSet n,
    I ^ L * ∫ ℓ, euclNumeratorKernelLoopParam a (restOffset e) M P 0 x ℓ = _
  rw [integral_congr_ae hslice, integral_const_mul, mul_left_comm, integral_integral_swap hK,
    ← integral_const_mul]
  refine congrArg _ (integral_congr_ae ?_)
  filter_upwards [hpos] with ℓ hℓ
  rw [integral_const_mul, lbl_prod_inv_eq_simplex _ hℓ]
  ring

end QED.TotalProof.Lbl

end
