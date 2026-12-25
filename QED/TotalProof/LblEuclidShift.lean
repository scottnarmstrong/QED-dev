/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblEuclidSoft
import QED.ChainProof.SetDModelGaussianTranslation
import QED.ChainProof.SetDPhotonLimSlice
import QED.ChainProof.SetDWardParamEuclidean
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# The imaginary translation at fixed Feynman parameters

At fixed positive Feynman parameters the completed square of the Euclidean denominators differs
from the kernel of `pvL` by an imaginary translation of the energies. The Laplace transform reduces
the equality of the two loop integrals to the translation of polynomial Gaussians.
-/

public section

open MeasureTheory Set Matrix Complex MvPolynomial Filter
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.ChainProof.SetDModel QED.ChainProof.SetDWard
open QED.Integration.Feynman (simplexPoint simplexSet simplexPoint_mem_stdSimplex)

namespace QED.TotalProof.Lbl

/-! ### The Laplace transform with a complex denominator -/

private theorem norm_laplace (n : ℕ) (Z : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖(t : ℂ) ^ n * exp (-(Z * t))‖ = t ^ n * Real.exp (-(Z.re * t)) := by
  rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg ht, norm_exp]
  simp

private theorem integrableOn_laplace (n : ℕ) {Z : ℂ} (hZ : 0 < Z.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ n * exp (-(Z * t))) (Ioi 0) := by
  have hr : IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-(Z.re * t))) (Ioi 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := n) (b := Z.re)
        (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)) one_pos hZ)
  refine Integrable.mono' hr (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (norm_laplace n Z ht.le).le

private theorem laplace_value (n : ℕ) {Z : ℂ} (hZ : 0 < Z.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ n * exp (-(Z * t)) = n.factorial * (Z ^ (n + 1))⁻¹ := by
  have hZ0 : Z ≠ 0 := by rintro rfl; simp at hZ
  induction n with
  | zero =>
    have h := integral_exp_mul_complex_Ioi (a := -Z) (by simpa using hZ) 0
    simp only [neg_mul] at h
    simp [h]
  | succ n ih =>
    have hd (t : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (n + 1) * exp (-(Z * t)))
        ((n + 1 : ℕ) * ((t : ℂ) ^ n * exp (-(Z * t))) -
          Z * ((t : ℂ) ^ (n + 1) * exp (-(Z * t)))) t := by
      have h1 := (hasDerivAt_id (t : ℂ)).pow (n + 1)
      have h2 := ((hasDerivAt_id (t : ℂ)).const_mul Z).neg.cexp
      refine ((h1.mul h2).comp_ofReal).congr_deriv ?_
      simp only [id, Pi.pow_apply, Pi.neg_apply, Nat.add_sub_cancel]
      ring
    have ht : Tendsto (fun t : ℝ => (t : ℂ) ^ (n + 1) * exp (-(Z * t))) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((n + 1 : ℕ) : ℝ) Z.re hZ).congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [norm_laplace _ _ ht, Real.rpow_natCast, neg_mul]
    have hi := ((integrableOn_laplace n hZ).const_mul ((n + 1 : ℕ) : ℂ)).sub
      ((integrableOn_laplace (n + 1) hZ).const_mul Z)
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hd t) hi ht
    simp only [ofReal_zero, ne_eq, Nat.succ_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      sub_zero] at h
    rw [integral_sub ((integrableOn_laplace n hZ).const_mul _)
      ((integrableOn_laplace (n + 1) hZ).const_mul Z), integral_const_mul, integral_const_mul, ih,
      sub_eq_zero] at h
    apply mul_left_cancel₀ hZ0
    rw [← h, Nat.factorial_succ]
    push_cast
    field_simp
    ring

private theorem laplace_inner (n : ℕ) {Z : ℂ} (hZ : 0 < Z.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ n * exp (-(Z * t))) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ n * exp (-(Z * t)) = n.factorial * (Z ^ (n + 1))⁻¹ ∧
      ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ n * exp (-(Z * t))‖ = n.factorial * (Z.re ^ (n + 1))⁻¹ := by
  refine ⟨integrableOn_laplace n hZ, laplace_value n hZ, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi fun t ht => norm_laplace n Z (le_of_lt ht)]
  have h := laplace_value n (Z := (Z.re : ℂ)) (by simpa using hZ)
  apply ofReal_injective
  rw [← integral_complex_ofReal]
  push_cast
  exact_mod_cast h

/-- Laplace transform of an absolutely convergent integral whose denominator has positive real
part. -/
theorem lbl_integral_laplace {E : Type*} [MeasurableSpace E] {μ : Measure E} [SFinite μ] (n : ℕ)
    (D N : E → ℂ) (hD : ∀ y, 0 < (D y).re) (hd : Measurable D) (hN : Measurable N)
    (hI : Integrable (fun y => ‖N y‖ * ((D y).re ^ (n + 1))⁻¹) μ) :
    (n.factorial : ℂ) * ∫ y, N y * (D y ^ (n + 1))⁻¹ ∂μ =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ n * ∫ y, N y * exp (-(D y * t)) ∂μ := by
  let F (q : E × ℝ) := N q.1 * ((q.2 : ℂ) ^ n * exp (-(D q.1 * q.2)))
  have hF : Measurable F := by
    have h1 : Measurable fun q : E × ℝ => N q.1 := hN.comp measurable_fst
    have h2 : Measurable fun q : E × ℝ => D q.1 := hd.comp measurable_fst
    have h3 : Measurable fun q : E × ℝ => (q.2 : ℂ) :=
      continuous_ofReal.measurable.comp measurable_snd
    exact h1.mul ((h3.pow_const n).mul (h2.mul h3).neg.cexp)
  have hInt : Integrable F (μ.prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Eventually.of_forall fun y => (laplace_inner n (hD y)).1.const_mul (N y)
    · refine (hI.const_mul (n.factorial : ℝ)).congr (Eventually.of_forall fun y => ?_)
      simp only [F, norm_mul (N y), integral_const_mul]
      rw [(laplace_inner n (hD y)).2.2]
      ring
  calc _ = ∫ y, (∫ t in Ioi (0 : ℝ), F (y, t)) ∂μ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [F, integral_const_mul]
        rw [(laplace_inner n (hD y)).2.1]
        ring
    _ = ∫ t in Ioi (0 : ℝ), (∫ y, F (y, t) ∂μ) := integral_integral_swap hInt
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only [F]
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun y => by ring)

/-! ### The completed square -/

variable {L n : ℕ}

/-- The offsets of the lines at rest. -/
@[expose] def restOffset (e : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : Fin 4 → ℝ := ![e i, 0, 0, 0]

theorem lineE_re (a : Fin (n + 1) → Fin L → ℝ) (e M : Fin (n + 1) → ℝ) (i : Fin (n + 1))
    (ℓ : Fin L → Fin 4 → ℝ) :
    (lineE a e M i ℓ).re = sqE (fun μ => ∑ s, a i s * ℓ s μ) + (M i ^ 2 - e i ^ 2) := by
  have h (r t u : ℝ) : ((r : ℂ) - 2 * I * u * t).re = r := by simp
  rw [lineE, h, add_sub_assoc]

theorem measurable_lineE (a : Fin (n + 1) → Fin L → ℝ) (e M : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) : Measurable (lineE a e M i) := by
  apply Continuous.measurable
  unfold lineE sqE
  fun_prop

/-- The combination of the lines, with the completed energy square still open. -/
private theorem sum_lineE (a : Fin (n + 1) → Fin L → ℝ) (e M z : Fin (n + 1) → ℝ)
    (ℓ : Fin L → Fin 4 → ℝ) :
    ∑ i, (z i : ℂ) * lineE a e M i ℓ = (euclQuad (symanzikMatrix a z) ℓ : ℂ) -
      2 * I * (∑ s, coefVec a z e s * ℓ s 0 : ℝ) + (∑ i, z i * (M i ^ 2 - e i ^ 2) : ℝ) := by
  have h : ∑ s, coefVec a z e s * ℓ s 0 = ∑ i, z i * (e i * ∑ s, a i s * ℓ s 0) := by
    simp only [coefVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => by ring
  rw [h, sd_euclQuad_eq_weighted_lineSquares, ofReal_sum, ofReal_sum, ofReal_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [lineE, sqE]
  push_cast
  ring

private theorem gaussianQuadratic_block (A : Matrix (Fin L) (Fin L) ℝ) (y : Fin L × Fin 4 → ℂ) :
    sdModelGaussianQuadratic (blockDiagonal fun _ : Fin 4 => A) y =
      ∑ i, ∑ j, (A i j : ℂ) * ∑ c : Fin 4, y (i, c) * y (j, c) := by
  simp only [sdModelGaussianQuadratic, Fintype.sum_prod_type, blockDiagonal_apply]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [apply_ite, ofReal_zero, ite_mul, zero_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [mul_assoc]

/-- The real energy vector `τ` in the flat coordinates. -/
private def flatEnergy (τ : Fin L → ℝ) (j : Fin L × Fin 4) : ℝ := if j.2 = 0 then τ j.1 else 0

private theorem quadratic_shift {A : Matrix (Fin L) (Fin L) ℝ} (hA : A.IsSymm) (τ : Fin L → ℝ)
    (ℓ : Fin L → Fin 4 → ℝ) :
    sdModelGaussianQuadratic (blockDiagonal fun _ : Fin 4 => A)
        (fun j => (ℓ j.1 j.2 : ℂ) - I * (flatEnergy τ j : ℂ)) =
      (euclQuad A ℓ : ℂ) - 2 * I * (∑ s, (A *ᵥ τ) s * ℓ s 0 : ℝ) - (τ ⬝ᵥ A *ᵥ τ : ℝ) := by
  have h1 : ∑ s, (A *ᵥ τ) s * ℓ s 0 = ∑ i, ∑ j, A i j * (ℓ i 0 * τ j) := by
    simp only [mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ s, (A *ᵥ τ) s * ℓ s 0 = ∑ i, ∑ j, A i j * (τ i * ℓ j 0) := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hA.apply i j]
    ring
  have h3 : τ ⬝ᵥ A *ᵥ τ = ∑ i, ∑ j, A i j * (τ i * τ j) := by
    simp only [mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h4 : 2 * I * ((∑ s, (A *ᵥ τ) s * ℓ s 0 : ℝ) : ℂ) =
      I * ((∑ i, ∑ j, A i j * (ℓ i 0 * τ j) : ℝ) : ℂ) +
        I * ((∑ i, ∑ j, A i j * (τ i * ℓ j 0) : ℝ) : ℂ) := by
    rw [← h1, ← h2]; ring
  rw [gaussianQuadratic_block, h4, h3]
  simp only [euclQuad, ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [← Finset.mul_sum, Fin.sum_univ_four, flatEnergy]
  simp only [ite_true, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
    show (3 : Fin 4) ≠ 0 by decide, ite_false]
  push_cast
  linear_combination ((A i j : ℂ) * τ i * τ j) * I_sq

private theorem symanzikV_rest (a : Fin (n + 1) → Fin L → ℝ) (e M z : Fin (n + 1) → ℝ) :
    symanzikV a (restOffset e) M z = ∑ i, z i * (M i ^ 2 - e i ^ 2) +
      coefVec a z e ⬝ᵥ (symanzikMatrix a z)⁻¹ *ᵥ coefVec a z e := by
  have hd (v w : Fin 4 → ℝ) (hv : ∀ c : Fin 3, v c.succ = 0) :
      Minkowski.dot v w = -(v 0 * w 0) := by
    rw [QED.Integration.TwoLoop.minkowski_dot_eq]
    simp [hv]
  have hv (s : Fin L) (c : Fin 3) : symanzikVector a (restOffset e) z s c.succ = 0 := by
    fin_cases c <;> simp [symanzikVector, restOffset]
  have h0 (s : Fin L) : symanzikVector a (restOffset e) z s 0 = coefVec a z e s := by
    simp [symanzikVector, restOffset, coefVec]
  have hp (i : Fin (n + 1)) : Minkowski.dot (restOffset e i) (restOffset e i) = -(e i * e i) := by
    rw [hd _ _ fun c => by fin_cases c <;> simp [restOffset]]
    simp [restOffset]
  rw [symanzikV]
  simp only [hd _ _ (hv _), h0, hp, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The combination of the lines is the translated square plus the Symanzik remainder. -/
private theorem sum_lineE_eq_shifted (a : Fin (n + 1) → Fin L → ℝ) (e M z : Fin (n + 1) → ℝ)
    (hA : (symanzikMatrix a z).PosDef) (ℓ : Fin L → Fin 4 → ℝ) :
    ∑ i, (z i : ℂ) * lineE a e M i ℓ =
      sdModelGaussianQuadratic (blockDiagonal fun _ : Fin 4 => symanzikMatrix a z)
        (fun j => (ℓ j.1 j.2 : ℂ) -
          I * (flatEnergy (energyShift a (restOffset e) z) j : ℂ)) +
      (symanzikV a (restOffset e) M z : ℝ) := by
  let A := symanzikMatrix a z
  let β := coefVec a z e
  have hτ : energyShift a (restOffset e) z = A⁻¹ *ᵥ β := by simp [energyShift, restOffset, A, β]
  have hAτ : A *ᵥ (A⁻¹ *ᵥ β) = β := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hA.det_pos.ne'.isUnit, one_mulVec]
  have hs : A.IsSymm := by
    ext s t
    simp only [A, transpose_apply, symanzikMatrix, of_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [quadratic_shift hs, sum_lineE, symanzikV_rest, hτ, hAτ, dotProduct_comm (A⁻¹ *ᵥ β)]
  push_cast
  ring

/-! ### Translation of the Gaussian -/

private noncomputable def centeredPolynomial (b : Fin L × Fin 4 → ℝ)
    (P : MvPolynomial (Fin L × Fin 4) ℂ) : MvPolynomial (Fin L × Fin 4) ℂ :=
  eval₂Hom C (fun j => if j.2 = 0 then C I * X j - C (b j : ℂ) else X j) P

private theorem eval_centeredPolynomial (b : Fin L × Fin 4 → ℝ)
    (P : MvPolynomial (Fin L × Fin 4) ℂ) (y : Fin L × Fin 4 → ℂ) :
    eval y (centeredPolynomial b P) =
      eval (fun j => if j.2 = 0 then I * y j - b j else y j) P := by
  rw [centeredPolynomial, map_eval₂Hom]
  simp only [coe_eval₂Hom, eval]
  congr 1
  · ext c
    exact eval₂_C _ _ _
  · funext j
    by_cases hj : j.2 = 0 <;> simp [hj]

private theorem shift_arg (a : Fin (n + 1) → Fin L → ℝ) (e : Fin (n + 1) → ℝ) (x : Fin n → ℝ)
    (ℓ : Fin L → Fin 4 → ℝ) (j : Fin L × Fin 4) :
    wickArg ℓ j - (loopParamShift a (restOffset e) x j.1 j.2 : ℂ) =
      if j.2 = 0 then I * (ℓ j.1 j.2 : ℂ) -
        (flatEnergy (energyShift a (restOffset e) (simplexPoint x)) j : ℂ) else ℓ j.1 j.2 := by
  obtain ⟨s, c⟩ := j
  induction c using Fin.cases with
  | zero => simp [wickArg, loopParamShift, loopMomenta, flatEnergy]
  | succ c =>
    have h : spatialShift a (restOffset e) (simplexPoint x) s c = 0 := by
      have h0 : coefVec a (simplexPoint x) (fun i => restOffset e i c.succ) = 0 := by
        funext s
        fin_cases c <;> simp [coefVec, restOffset]
      simp [spatialShift, h0]
    simp [wickArg, loopParamShift, loopMomenta, Fin.succ_ne_zero, h]

private theorem gaussian_shift (a : Fin (n + 1) → Fin L → ℝ) (e M : Fin (n + 1) → ℝ)
    (P : MvPolynomial (Fin L × Fin 4) ℂ) (x : Fin n → ℝ)
    (hA : (symanzikMatrix a (simplexPoint x)).PosDef) {t : ℝ} (ht : 0 < t) :
    (∫ ℓ : Fin L → Fin 4 → ℝ, eval (wickArg ℓ) P *
        exp (-((∑ i, (simplexPoint x i : ℂ) * lineE a e M i ℓ) * t))) =
      ∫ ℓ : Fin L → Fin 4 → ℝ,
        eval (fun j => wickArg ℓ j - (loopParamShift a (restOffset e) x j.1 j.2 : ℂ)) P *
          exp (-(((euclQuad (symanzikMatrix a (simplexPoint x)) ℓ : ℂ) +
            (symanzikV a (restOffset e) M (simplexPoint x) : ℝ)) * t)) := by
  let A := symanzikMatrix a (simplexPoint x)
  let B := blockDiagonal (fun _ : Fin 4 => A)
  let V := symanzikV a (restOffset e) M (simplexPoint x)
  let b := flatEnergy (energyShift a (restOffset e) (simplexPoint x))
  let c := MeasurableEquiv.curry (Fin L) (Fin 4) ℝ
  have hc : MeasurePreserving c volume volume := measurePreserving_loopWick_curry L 4
  have hB : (t • B).PosDef := by
    have h := posDef_blockDiagonal_loopWick (K := 4) hA
    refine PosDef.of_dotProduct_mulVec_pos (h.1.smul (by simp [IsSelfAdjoint])) fun y hy => ?_
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos ht (h.dotProduct_mulVec_pos hy)
  have hsm (y : Fin L × Fin 4 → ℂ) :
      sdModelGaussianQuadratic (t • B) y = sdModelGaussianQuadratic B y * t := by
    simp only [sdModelGaussianQuadratic, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  have hq (y : Fin L × Fin 4 → ℝ) :
      sdModelGaussianQuadratic B (fun j => (y j : ℂ)) = (euclQuad A (c y) : ℂ) := by
    rw [gaussianQuadratic_block]
    simp only [euclQuad, ofReal_sum, ofReal_mul]
    rfl
  have hT := sdModel_integral_gaussian_translate hB (centeredPolynomial b P) b (-I)
  simp only [hsm, eval_centeredPolynomial] at hT
  rw [← hc.integral_comp c.measurableEmbedding, ← hc.integral_comp c.measurableEmbedding]
  have h1 (y : Fin L × Fin 4 → ℝ) : eval (wickArg (c y)) P =
      eval (fun j => if j.2 = 0 then I * ((y j : ℂ) + -I * (b j : ℂ)) - b j
        else (y j : ℂ) + -I * (b j : ℂ)) P := by
    apply congrArg (fun f => eval f P)
    funext j
    by_cases hj : j.2 = 0
    · obtain ⟨s, k⟩ := j
      simp only at hj
      subst hj
      simp only [wickArg, ite_true, show c y s 0 = y (s, 0) from rfl]
      linear_combination (b (s, 0) : ℂ) * I_sq
    · simp only [wickArg, hj, ite_false, b, flatEnergy, ofReal_zero, mul_zero, add_zero]
      rfl
  have h2 (y : Fin L × Fin 4 → ℝ) :
      ∑ i, (simplexPoint x i : ℂ) * lineE a e M i (c y) =
        sdModelGaussianQuadratic B (fun j => (y j : ℂ) + -I * (b j : ℂ)) + (V : ℂ) := by
    rw [sum_lineE_eq_shifted a e M _ hA]
    simp only [neg_mul, ← sub_eq_add_neg]
    rfl
  have h3 (y : Fin L × Fin 4 → ℝ) :
      eval (fun j => wickArg (c y) j - (loopParamShift a (restOffset e) x j.1 j.2 : ℂ)) P =
        eval (fun j => if j.2 = 0 then I * (y j : ℂ) - b j else (y j : ℂ)) P := by
    simp only [shift_arg]
    rfl
  change _ = ∫ y, eval (fun j => wickArg (c y) j - _) P *
    exp (-(((euclQuad A (c y) : ℂ) + (V : ℂ)) * t))
  simp only [h1, h2, h3, ← hq, add_mul, neg_add, exp_add, ← mul_assoc, integral_mul_const]
  exact congrArg (fun q : ℂ => q * exp (-(V * t : ℂ))) hT

/-- At positive Feynman parameters the Euclidean loop integral with the lines `lineE` equals the
loop integral of `pvL`. -/
theorem lbl_slice_shift (a : Fin (n + 1) → Fin L → ℝ) (e M : Fin (n + 1) → ℝ)
    (P : MvPolynomial (Fin L × Fin 4) ℂ) (hdeg : P.totalDegree + 4 * L < 2 * (n + 1))
    (hM : ∀ i, e i ^ 2 ≤ M i ^ 2) (hM' : ∃ i, e i ^ 2 < M i ^ 2)
    {x : Fin n → ℝ} (hx : x ∈ simplexSet n) (hpos : ∀ i, 0 < simplexPoint x i)
    (hA : (symanzikMatrix a (simplexPoint x)).PosDef)
    (hI : Integrable (fun ℓ : Fin L → Fin 4 → ℝ => ‖eval (wickArg ℓ) P‖ *
      ((∑ i, simplexPoint x i * (lineE a e M i ℓ).re) ^ (n + 1))⁻¹)) :
    ∫ ℓ : Fin L → Fin 4 → ℝ, eval (wickArg ℓ) P *
        ((∑ i, (simplexPoint x i : ℂ) * lineE a e M i ℓ) ^ (n + 1))⁻¹ =
      ∫ ℓ, euclNumeratorKernelLoopParam a (restOffset e) M P 0 x ℓ := by
  let A := symanzikMatrix a (simplexPoint x)
  let V := symanzikV a (restOffset e) M (simplexPoint x)
  have hc : 0 < ∑ i, simplexPoint x i * (M i ^ 2 - e i ^ 2) := by
    obtain ⟨i, hi⟩ := hM'
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hpos i).le (sub_nonneg.mpr (hM i)))
      ⟨i, Finset.mem_univ _, mul_pos (hpos i) (sub_pos.mpr hi)⟩
  have hV : 0 < V := by
    have h := hA.inv.posSemidef.dotProduct_mulVec_nonneg (coefVec a (simplexPoint x) e)
    simp only [star_trivial] at h
    simp only [V, symanzikV_rest]
    linarith
  have hQ (ℓ : Fin L → Fin 4 → ℝ) : 0 ≤ euclQuad A ℓ := by
    rw [sd_euclQuad_eq_weighted_lineSquares]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (hpos i).le (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hre (ℓ : Fin L → Fin 4 → ℝ) : (∑ i, (simplexPoint x i : ℂ) * lineE a e M i ℓ).re =
      ∑ i, simplexPoint x i * (lineE a e M i ℓ).re := by
    simp only [re_sum, re_ofReal_mul]
  have hD (ℓ : Fin L → Fin 4 → ℝ) :
      0 < (∑ i, (simplexPoint x i : ℂ) * lineE a e M i ℓ).re := by
    rw [hre]
    refine hc.trans_le (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hpos i).le)
    rw [lineE_re]
    exact le_add_of_nonneg_left (sqE_nonneg _)
  have hW : Continuous fun ℓ : Fin L → Fin 4 → ℝ => wickArg ℓ := by
    refine continuous_pi fun j => ?_
    by_cases hj : j.2 = 0 <;> simp only [wickArg, hj, ite_true, ite_false] <;> fun_prop
  have hL := lbl_integral_laplace (μ := (volume : Measure (Fin L → Fin 4 → ℝ))) n
    (fun ℓ => ∑ i, (simplexPoint x i : ℂ) * lineE a e M i ℓ) (fun ℓ => eval (wickArg ℓ) P) hD
    (Finset.measurable_sum _ fun i _ => (measurable_lineE a e M i).const_mul _)
    ((MvPolynomial.continuous_eval P).comp hW).measurable (by simpa only [hre] using hI)
  have hS := sd_integrable_wickKernel_slice a (restOffset e) M P hx hA hV hdeg
  have hQm : Measurable fun ℓ : Fin L → Fin 4 → ℝ => euclQuad A ℓ := by
    apply Continuous.measurable
    unfold euclQuad
    fun_prop
  have hR := lbl_integral_laplace (μ := (volume : Measure (Fin L → Fin 4 → ℝ))) n
    (fun ℓ => (euclQuad A ℓ : ℂ) + (V : ℝ))
    (fun ℓ => eval (fun j => wickArg ℓ j - (loopParamShift a (restOffset e) x j.1 j.2 : ℂ)) P)
    (fun ℓ => by simpa using add_pos_of_nonneg_of_pos (hQ ℓ) hV)
    ((continuous_ofReal.measurable.comp hQm).add_const _)
    ((MvPolynomial.continuous_eval P).comp (continuous_pi fun j =>
      ((continuous_apply j).comp hW).sub continuous_const)).measurable
    (by
      refine hS.norm.congr (Eventually.of_forall fun ℓ => ?_)
      simp only [euclNumeratorKernelLoopParam, ofReal_zero, zero_mul, sub_zero, norm_mul,
        norm_inv, norm_pow, ← ofReal_add, norm_real, ofReal_re]
      rw [Real.norm_of_nonneg (add_pos_of_nonneg_of_pos (hQ ℓ) hV).le])
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  apply mul_left_cancel₀ hf
  refine hL.trans ?_
  simp only [euclNumeratorKernelLoopParam, ofReal_zero, zero_mul, sub_zero]
  refine Eq.trans ?_ hR.symm
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  exact congrArg _ (gaussian_shift a e M P x hA ht)

end QED.TotalProof.Lbl

end
