/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.LoopWickCovStein
import QED.Integration.LoopParamEnergy
import QED.Integration.LoopWickGrowth
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Wick moments at a positive real remainder

The zero-regulator kernel is absolutely integrable in the convergent degree
range. It bounds all the vertical translates by imaginary regulators, so the
Stein recursion extends to the positive real remainder.
-/

public section

open Complex Matrix MeasureTheory MvPolynomial Filter Set
open scoped Topology
open QED.Integration.LoopWick

namespace QED.ChainProof.SetDModel

private theorem euclQuad_columns {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ)
    (ℓ : Fin L → Fin 4 → ℝ) :
    euclQuad A ℓ = ∑ c : Fin 4, (fun r => ℓ r c) ⬝ᵥ A *ᵥ (fun r => ℓ r c) := by
  simp only [euclQuad, dotProduct, mulVec, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ => by ring

/-- The Euclidean quadratic form is nonnegative for a positive-definite loop matrix. -/
theorem sdModel_euclQuad_nonneg {L : ℕ} {A : Matrix (Fin L) (Fin L) ℝ}
    (hA : A.PosDef) (ℓ : Fin L → Fin 4 → ℝ) : 0 ≤ euclQuad A ℓ := by
  rw [euclQuad_columns]
  exact Finset.sum_nonneg fun c _ =>
    QED.Integration.LoopParam.quadratic_nonneg_loopParam hA (fun r => ℓ r c)

private theorem continuous_wickP {L : ℕ} (P : MvPolynomial (Fin L × Fin 4) ℂ) :
    Continuous (fun ℓ : Fin L → Fin 4 → ℝ => eval (wickArg ℓ) P) := by
  apply P.continuous_eval.comp
  refine continuous_pi fun i => ?_
  by_cases hi : i.2 = 0
  · simp only [wickArg, hi, ite_true]
    fun_prop
  · simp only [wickArg, hi, ite_false]
    fun_prop

/-- Absolute integrability for the Wick functional throughout the slit plane. -/
theorem sdModel_integrable_wick_of_slitPlane {L n : ℕ} {A : Matrix (Fin L) (Fin L) ℝ}
    (hA : A.PosDef) {w : ℂ} (hw : w ∈ slitPlane) (P : MvPolynomial (Fin L × Fin 4) ℂ)
    (hn : P.totalDegree + 4 * L < 2 * n) :
    Integrable (fun ℓ : Fin L → Fin 4 → ℝ =>
      eval (wickArg ℓ) P * ((((euclQuad A ℓ : ℝ) : ℂ) + w) ^ n)⁻¹) := by
  let e := MeasurableEquiv.curry (Fin L) (Fin 4) ℝ
  let B := blockDiagonal (fun _ : Fin 4 => A)
  have he : MeasurePreserving e volume volume := measurePreserving_loopWick_curry L 4
  have hq (x : Fin L × Fin 4 → ℝ) : euclQuad A (e x) = x ⬝ᵥ B *ᵥ x := by
    rw [euclQuad_columns, dotProduct_blockDiagonal_loopWick]
    rfl
  have hs : ((P.totalDegree : ℝ) + Fintype.card (Fin L × Fin 4)) / 2 < (n : ℂ).re := by
    have hc : (P.totalDegree : ℝ) + 4 * L < 2 * (n : ℝ) := by exact_mod_cast hn
    simp [Fintype.card_prod]
    linarith
  let f (x : Fin L × Fin 4 → ℝ) := eval (wickArg (e x)) P
  have hcont : Continuous f := by
    apply P.continuous_eval.comp
    refine continuous_pi fun i => ?_
    by_cases hi : i.2 = 0
    · simp only [wickArg, hi, ite_true]
      exact continuous_const.mul (continuous_ofReal.comp (continuous_apply (i.1, 0)))
    · simp only [wickArg, hi, ite_false]
      exact continuous_ofReal.comp (continuous_apply i)
  have hnorm (x : Fin L × Fin 4 → ℝ) (i : Fin L × Fin 4) : ‖wickArg (e x) i‖ ≤ max 1 ‖x‖ := by
    by_cases hi : i.2 = 0
    · simp only [wickArg, hi, ite_true, norm_mul, norm_I, one_mul, norm_real]
      exact (norm_le_pi_norm x (i.1, 0)).trans (le_max_right _ _)
    · simp only [wickArg, hi, ite_false, norm_real]
      exact (norm_le_pi_norm x i).trans (le_max_right _ _)
  rw [← he.integrable_comp_emb e.measurableEmbedding]
  change Integrable (fun x => f x * ((((euclQuad A (e x) : ℝ) : ℂ) + w) ^ n)⁻¹)
  simp_rw [hq, ← cpow_natCast, ← cpow_neg]
  exact integrable_growth_mul_quadratic_cpow_loopWick (posDef_blockDiagonal_loopWick hA)
    hw hs hcont (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (fun x => norm_eval_le_loopWick P (le_max_left _ _) (hnorm x))

private theorem tendsto_wickIntegral_regulator {L n : ℕ} {A : Matrix (Fin L) (Fin L) ℝ}
    (hA : A.PosDef) {v : ℝ} (hv : 0 < v) (P : MvPolynomial (Fin L × Fin 4) ℂ)
    (hn : P.totalDegree + 4 * L < 2 * n) :
    Tendsto (fun ε : ℝ => wickIntegral A ((v : ℂ) - (ε : ℂ) * I) n P)
      (𝓝[>] 0) (𝓝 (wickIntegral A (v : ℂ) n P)) := by
  let k (ℓ : Fin L → Fin 4 → ℝ) := (((euclQuad A ℓ : ℝ) : ℂ) + (v : ℂ))
  let F (ε : ℝ) (ℓ : Fin L → Fin 4 → ℝ) :=
    eval (wickArg ℓ) P * (((k ℓ - (ε : ℂ) * I) ^ n)⁻¹)
  have hk (ℓ : Fin L → Fin 4 → ℝ) : 0 < (k ℓ).re := by
    simpa only [k, add_re, ofReal_re] using add_pos_of_nonneg_of_pos
      (sdModel_euclQuad_nonneg hA ℓ) hv
  have hnorm (ℓ : Fin L → Fin 4 → ℝ) (ε : ℝ) : ‖F ε ℓ‖ ≤ ‖F 0 ℓ‖ := by
    have hreal : ‖k ℓ‖ = (k ℓ).re := by
      change ‖((euclQuad A ℓ : ℝ) : ℂ) + (v : ℂ)‖ = (k ℓ).re
      have hsum : 0 < euclQuad A ℓ + v :=
        add_pos_of_nonneg_of_pos (sdModel_euclQuad_nonneg hA ℓ) hv
      rw [← ofReal_add, norm_real, Real.norm_eq_abs, abs_of_pos hsum]
      simp only [k, add_re, ofReal_re]
    have hb : ‖k ℓ‖ ≤ ‖k ℓ - (ε : ℂ) * I‖ := by
      have he : (k ℓ - (ε : ℂ) * I).re = (k ℓ).re := by simp
      exact hreal.trans_le (he ▸ re_le_norm _)
    simp only [F, ofReal_zero, zero_mul, sub_zero, norm_mul, norm_inv, norm_pow]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (pow_pos (hreal ▸ hk ℓ) _) (pow_le_pow_left₀ (norm_nonneg _) hb _))
      (norm_nonneg _)
  have hmeas (ε : ℝ) : AEStronglyMeasurable (F ε) volume := by
    have hqc : Continuous (fun ℓ : Fin L → Fin 4 → ℝ => k ℓ) := by
      simp only [k, euclQuad]
      fun_prop
    exact ((continuous_wickP P).measurable.mul
      (((hqc.measurable.sub measurable_const).pow_const n).inv)).aestronglyMeasurable
  have h0 : Integrable (F 0) := by
    simpa only [F, k, ofReal_zero, zero_mul, sub_zero] using
      sdModel_integrable_wick_of_slitPlane hA (w := (v : ℂ))
        (ofReal_mem_slitPlane.mpr hv) P hn
  have hF (ε : ℝ) :
      wickIntegral A ((v : ℂ) - (ε : ℂ) * I) n P = ∫ ℓ, F ε ℓ := by
    simp only [wickIntegral, F, k, add_sub_assoc]
  have hF₀ : wickIntegral A (v : ℂ) n P = ∫ ℓ, F 0 ℓ := by
    simpa only [ofReal_zero, zero_mul, sub_zero] using hF 0
  simp only [hF, hF₀]
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall hmeas)
    (Eventually.of_forall fun ε => Eventually.of_forall fun ℓ => hnorm ℓ ε) h0.norm ?_
  filter_upwards with ℓ
  have hcont : ContinuousAt (fun ε => F ε ℓ) 0 := by
    apply continuousAt_const.mul
    apply ContinuousAt.inv₀ ((by fun_prop : ContinuousAt (fun ε : ℝ =>
      k ℓ - (ε : ℂ) * I) 0).pow n)
    refine pow_ne_zero n fun h => (hk ℓ).ne' ?_
    simp only [ofReal_zero, zero_mul, sub_zero] at h
    exact congrArg Complex.re h
  exact hcont.continuousWithinAt

/-- Stein contraction at a positive real completed-square remainder. -/
theorem sdModel_wickIntegral_mul_X_of_pos {L n : ℕ} {A : Matrix (Fin L) (Fin L) ℝ}
    (hA : A.PosDef) {v : ℝ} (hv : 0 < v) (P : MvPolynomial (Fin L × Fin 4) ℂ)
    (i : Fin L × Fin 4) (hn : P.totalDegree + 4 * L + 1 < 2 * n) :
    wickIntegral A (v : ℂ) n (P * X i) = (1 / (2 * ((n : ℂ) - 1))) *
      wickIntegral A (v : ℂ) (n - 1) (wickCovDeriv (wickCovContraction A i) P) := by
  let w (ε : ℝ) := (v : ℂ) - (ε : ℂ) * I
  let Q := wickCovDeriv (wickCovContraction A i) P
  let c : ℂ := 1 / (2 * ((n : ℂ) - 1))
  have hl : Tendsto (fun ε => wickIntegral A (w ε) n (P * X i)) (𝓝[>] 0)
      (𝓝 (wickIntegral A (v : ℂ) n (P * X i))) := by
    have hd := totalDegree_mul P (X i)
    simp only [totalDegree_X] at hd
    exact tendsto_wickIntegral_regulator hA hv _ (by omega)
  have hr : Tendsto (fun ε => c * wickIntegral A (w ε) (n - 1) Q) (𝓝[>] 0)
      (𝓝 (c * wickIntegral A (v : ℂ) (n - 1) Q)) := by
    by_cases h : P.totalDegree = 0
    · simp only [Q, wickCovDeriv_eq_zero_of_degree_zero _ P h, wickIntegral,
        map_zero, zero_mul, integral_zero, mul_zero]
      exact tendsto_const_nhds
    · have hq : Q.totalDegree ≤ P.totalDegree - 1 := totalDegree_wickCovDeriv_le _ _
      exact (tendsto_wickIntegral_regulator hA hv Q (n := n - 1) (by omega)).const_mul c
  apply tendsto_nhds_unique hl
  refine hr.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hw : (w ε).im < 0 := by
    simp [w, mem_Ioi.mp hε]
  exact (wickIntegral_mul_X hA hw P i hn).symm

/-- The constant Wick moment for the four spacetime columns. -/
@[expose] noncomputable def sdModelWickScalar {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ)
    (v : ℝ) (n : ℕ) : ℂ :=
  (Real.pi : ℂ) ^ (2 * L) * (Gamma ((n : ℂ) - 2 * L) / Gamma n) *
    ((A.det : ℂ) ^ 2)⁻¹ * (v : ℂ) ^ (2 * (L : ℂ) - n)

/-- Scalar Wick integration with the determinant of the repeated loop block. -/
theorem sdModel_wickIntegral_C_of_pos {L n : ℕ} {A : Matrix (Fin L) (Fin L) ℝ}
    (hA : A.PosDef) {v : ℝ} (hv : 0 < v) (hn : 2 * L < n) (c : ℂ) :
    wickIntegral A (v : ℂ) n (C c) = c * sdModelWickScalar A v n := by
  let C₀ := blockDiagonal (fun _ : Fin 4 => A)
  let p : Fin (4 * L) ≃ Fin L × Fin 4 :=
    (finCongr (Nat.mul_comm 4 L)).trans finProdFinEquiv.symm
  let f := MeasurableEquiv.piCongrLeft (fun _ : Fin L × Fin 4 => ℝ) p
  let e := f.trans (MeasurableEquiv.curry (Fin L) (Fin 4) ℝ)
  let B := C₀.submatrix p p
  have hb : B.PosDef := (posDef_blockDiagonal_loopWick hA).submatrix p.injective
  have he : MeasurePreserving e volume volume := (measurePreserving_loopWick_curry L 4).comp
    (volume_measurePreserving_piCongrLeft _ p)
  have hdet : B.det = A.det ^ 4 := by
    simp [B, C₀, det_submatrix_equiv_self, det_blockDiagonal]
  have hq (x : Fin (4 * L) → ℝ) : euclQuad A (e x) = x ⬝ᵥ B *ᵥ x := by
    have hh : x ⬝ᵥ B *ᵥ x = f x ⬝ᵥ C₀ *ᵥ f x := by
      simp only [dotProduct, mulVec, B, submatrix_apply]
      refine Fintype.sum_equiv p _ _ fun i => ?_
      congr 1
      · exact (MeasurableEquiv.piCongrLeft_apply_apply p (β := fun _ => ℝ) x i).symm
      · refine Fintype.sum_equiv p _ _ fun j => ?_
        exact congrArg (C₀ (p i) (p j) * ·)
          (MeasurableEquiv.piCongrLeft_apply_apply p (β := fun _ => ℝ) x j).symm
    rw [hh, euclQuad_columns, show C₀ = blockDiagonal (fun _ : Fin 4 => A) from rfl,
      dotProduct_blockDiagonal_loopWick]
    rfl
  have hn' : ((4 * L : ℕ) : ℝ) / 2 < (n : ℂ).re := by
    have h : (2 : ℝ) * L < n := by exact_mod_cast hn
    simp only [natCast_re, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hgamma := integral_dotProduct_mulVec_add_cpow_loopWick hb
    (ofReal_mem_slitPlane.mpr hv) hn'
  unfold wickIntegral
  simp only [eval_C, integral_const_mul]
  rw [← he.integral_comp']
  change c * (∫ x, ((((euclQuad A (e x) : ℝ) : ℂ) + (v : ℂ)) ^ n)⁻¹) = _
  simp_rw [hq, ← cpow_natCast, ← cpow_neg]
  rw [hgamma, hdet, show Real.sqrt (A.det ^ 4) = A.det ^ 2 by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sqrt_sq (sq_nonneg _)]]
  unfold sdModelWickScalar
  have hL : ((4 * L : ℕ) : ℂ) / 2 = 2 * (L : ℂ) := by push_cast; ring
  rw [hL, ofReal_pow, ← cpow_natCast (Real.pi : ℂ) (2 * L)]
  push_cast
  ring

/-- Finite linearity at a positive real remainder in the convergent degree range. -/
theorem sdModel_wickIntegral_finsetSum_of_pos {κ : Type*} {L n : ℕ}
    {A : Matrix (Fin L) (Fin L) ℝ} (hA : A.PosDef) {v : ℝ} (hv : 0 < v) (s : Finset κ)
    (P : κ → MvPolynomial (Fin L × Fin 4) ℂ)
    (hn : ∀ j ∈ s, (P j).totalDegree + 4 * L < 2 * n) :
    wickIntegral A (v : ℂ) n (∑ j ∈ s, P j) = ∑ j ∈ s, wickIntegral A (v : ℂ) n (P j) := by
  simp only [wickIntegral, map_sum, Finset.sum_mul]
  exact integral_finsetSum s fun i hi =>
    sdModel_integrable_wick_of_slitPlane hA (ofReal_mem_slitPlane.mpr hv) (P i) (hn i hi)

end QED.ChainProof.SetDModel
