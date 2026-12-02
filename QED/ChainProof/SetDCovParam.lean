/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.LoopParamLimit
public import QED.TwoLoop.LimitCovarianceLorentz
public import QED.Integration.LoopWickCov
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Lorentz substitution in completed-square parametric integrals -/

public section

open Complex Matrix MeasureTheory MvPolynomial Filter
open QED.Integration.LoopWick QED.Integration.LoopParam
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.TwoLoop.LimitCovariance
open scoped Topology

namespace QED.ChainProof.SetDCov

variable {l n : ℕ} {L : Matrix (Fin 4) (Fin 4) ℝ}
  {S T : Matrix (Fin 4) (Fin 4) ℂ}

private theorem mulVec_sum_smul_cov {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (v : ι → Fin 4 → ℝ) :
    L *ᵥ (∑ i, w i • v i) = ∑ i, w i • (L *ᵥ v i) := by
  rw [Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul]

private theorem symanzikVector_map (a : Fin (n + 1) → Fin l → ℝ)
    (p : Fin (n + 1) → Fin 4 → ℝ) (z : Fin (n + 1) → ℝ) (s : Fin l) :
    symanzikVector a (fun i => L *ᵥ p i) z s = L *ᵥ symanzikVector a p z s := by
  let w (i : Fin (n + 1)) := z i * a i s
  have he (v : Fin (n + 1) → Fin 4 → ℝ) :
      symanzikVector a v z s = ∑ i, w i • v i := by
    funext j
    simp only [symanzikVector, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w]
  rw [he, he, mulVec_sum_smul_cov]

theorem symanzikV_map (hS : IsSpinLift L S T) (a : Fin (n + 1) → Fin l → ℝ)
    (p : Fin (n + 1) → Fin 4 → ℝ) (M z : Fin (n + 1) → ℝ) :
    symanzikV a (fun i => L *ᵥ p i) M z = symanzikV a p M z := by
  simp only [symanzikV, symanzikVector_map, hS.dot_mulVec]

private theorem loopParamShift_sum (a : Fin (n + 1) → Fin l → ℝ)
    (p : Fin (n + 1) → Fin 4 → ℝ) (x : Fin n → ℝ) (s : Fin l) :
    loopParamShift a p x s = ∑ t, (symanzikMatrix a (simplexPoint x))⁻¹ s t •
      symanzikVector a p (simplexPoint x) t := by
  funext μ
  induction μ using Fin.cases <;>
    simp only [loopParamShift, loopMomenta, Fin.cons_zero, Fin.cons_succ, energyShift,
      spatialShift, mulVec, dotProduct, coefVec, symanzikVector, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]

theorem loopParamShift_map (a : Fin (n + 1) → Fin l → ℝ)
    (p : Fin (n + 1) → Fin 4 → ℝ) (x : Fin n → ℝ) (s : Fin l) :
    loopParamShift a (fun i => L *ᵥ p i) x s = L *ᵥ loopParamShift a p x s := by
  simp only [loopParamShift_sum, symanzikVector_map, mulVec_sum_smul_cov]

theorem wickCovMetric_map (hS : IsSpinLift L S T) : L * wickCovMetric * Lᵀ = wickCovMetric := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, wickCovMetric, Matrix.of_apply,
    Finset.sum_mul, mul_right_comm]
  rw [Finset.sum_comm]
  exact hS.lorentz_left i j

theorem loopParamEval_ext {P Q : MvPolynomial (Fin l × Fin 4) ℂ}
    (h : ∀ k, loopParamEval P k = loopParamEval Q k) : P = Q := by
  let U : Set ℂ := Set.range (Complex.ofReal : ℝ → ℂ)
  have hU : U.Infinite := Set.infinite_range_of_injective Complex.ofReal_injective
  apply MvPolynomial.funext_set (s := fun _ => U) (fun _ => hU)
  intro x hx
  have hx' (j : Fin l × Fin 4) : ∃ t : ℝ, (t : ℂ) = x j := hx j (Set.mem_univ _)
  choose k hk using hx'
  simpa only [loopParamEval, hk, Prod.mk.eta] using h (fun i j => k (i, j))

private theorem euclQuad_nonneg_cov {A : Matrix (Fin l) (Fin l) ℝ}
    (hA : A.PosDef) (k : Fin l → Fin 4 → ℝ) : 0 ≤ euclQuad A k := by
  have he : euclQuad A k = ∑ μ : Fin 4, (fun s => k s μ) ⬝ᵥ A *ᵥ (fun s => k s μ) := by
    simp only [euclQuad, dotProduct, mulVec, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ (α := Fin 4)) (t := Finset.univ (α := Fin l))]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm (s := Finset.univ (α := Fin 4)) (t := Finset.univ (α := Fin l))]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun μ _ => by ring
  rw [he]
  exact Finset.sum_nonneg fun μ _ => quadratic_nonneg_loopParam hA _

private noncomputable def wickRealKernel (A : Matrix (Fin l) (Fin l) ℝ)
    (w ε : ℝ) (P : MvPolynomial (Fin l × Fin 4) ℂ) (d : ℕ) (k : Fin l → Fin 4 → ℝ) : ℂ :=
  eval (wickArg k) P * (((euclQuad A k : ℂ) + (w : ℂ) - (ε : ℂ) * I) ^ d)⁻¹

private theorem norm_wickRealKernel_bound {A : Matrix (Fin l) (Fin l) ℝ} (hA : A.PosDef)
    {w : ℝ} (hw : 0 < w) (ε : ℝ) (P : MvPolynomial (Fin l × Fin 4) ℂ) (d : ℕ)
    (k : Fin l → Fin 4 → ℝ) :
    ‖wickRealKernel A w ε P d k‖ ≤ (1 + w⁻¹) ^ d * ‖wickRealKernel A w 1 P d k‖ := by
  let r := euclQuad A k + w
  have hrw : w ≤ r := le_add_of_nonneg_left (euclQuad_nonneg_cov hA k)
  have hr : 0 < r := hw.trans_le hrw
  have hrε : r ≤ ‖(r : ℂ) - (ε : ℂ) * I‖ := by
    simpa using re_le_norm ((r : ℂ) - (ε : ℂ) * I)
  have hw' : 1 ≤ w⁻¹ * r := by
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hw).2 (by simpa using hrw)
  have hnorm : ‖(r : ℂ) - I‖ ≤ (1 + w⁻¹) * ‖(r : ℂ) - (ε : ℂ) * I‖ := calc
    _ ≤ r + 1 := by simpa [abs_of_pos hr] using norm_sub_le (r : ℂ) I
    _ ≤ (1 + w⁻¹) * r := by linarith only [hw']
    _ ≤ _ := mul_le_mul_of_nonneg_left hrε (by positivity)
  have hn := pow_le_pow_left₀ (norm_nonneg _) hnorm d
  rw [mul_pow] at hn
  have h₁ : 0 < ‖(r : ℂ) - I‖ ^ d := by
    have h : r ≤ ‖(r : ℂ) - I‖ := by simpa using re_le_norm ((r : ℂ) - I)
    exact pow_pos (hr.trans_le h) _
  have h₂ : 0 < ‖(r : ℂ) - (ε : ℂ) * I‖ ^ d := pow_pos (hr.trans_le hrε) _
  have hi : (‖(r : ℂ) - (ε : ℂ) * I‖ ^ d)⁻¹ ≤
      (1 + w⁻¹) ^ d * (‖(r : ℂ) - I‖ ^ d)⁻¹ := by
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ h₂ h₁, one_mul]
    exact hn
  simpa only [wickRealKernel, r, ofReal_add, ofReal_one, one_mul, norm_mul, norm_inv,
    norm_pow, mul_left_comm (‖eval (wickArg k) P‖)] using
    mul_le_mul_of_nonneg_left hi (norm_nonneg (eval (wickArg k) P))

private theorem tendsto_wickRealKernel {A : Matrix (Fin l) (Fin l) ℝ} (hA : A.PosDef)
    {w : ℝ} (hw : 0 < w) (P : MvPolynomial (Fin l × Fin 4) ℂ) {d : ℕ}
    (hd : P.totalDegree + 4 * l < 2 * d) :
    Tendsto (fun ε => ∫ k, wickRealKernel A w ε P d k) (𝓝[>] 0)
      (𝓝 (∫ k, wickRealKernel A w 0 P d k)) := by
  have hcont (ε : ℝ) : Continuous fun k => wickRealKernel A w ε P d k := by
    have hW : Continuous (wickArg : (Fin l → Fin 4 → ℝ) → Fin l × Fin 4 → ℂ) := by
      refine continuous_pi fun j => ?_
      by_cases hj : j.2 = 0 <;> simp only [wickArg, hj, ite_true, ite_false] <;> fun_prop
    have hden (k : Fin l → Fin 4 → ℝ) :
        (euclQuad A k : ℂ) + (w : ℂ) - (ε : ℂ) * I ≠ 0 := by
      intro he
      have hh := congrArg Complex.re he
      simp only [add_re, sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
        mul_zero, zero_mul, sub_zero, zero_re] at hh
      exact (add_pos_of_nonneg_of_pos (euclQuad_nonneg_cov hA k) hw).ne' hh
    unfold wickRealKernel
    exact (P.continuous_eval.comp hW).mul
      ((Continuous.pow (by unfold euclQuad; fun_prop) _).inv₀ (fun k => pow_ne_zero _ (hden k)))
  have hbound : Integrable (fun k => (1 + w⁻¹) ^ d * ‖wickRealKernel A w 1 P d k‖) := by
    have h := integrable_wickArg_mul_inv_euclQuad_pow_loopWick hA
      (w := (w : ℂ) - I) (by simp) P hd
    simpa only [wickRealKernel, ofReal_one, one_mul, add_sub_assoc] using
      h.norm.const_mul ((1 + w⁻¹) ^ d)
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun ε => (hcont ε).aestronglyMeasurable)
    (Eventually.of_forall fun ε => Eventually.of_forall (norm_wickRealKernel_bound hA hw ε P d))
    hbound (Eventually.of_forall fun k => ?_)
  apply Tendsto.mono_left _ nhdsWithin_le_nhds
  have hne : (euclQuad A k : ℂ) + (w : ℂ) - ((0 : ℝ) : ℂ) * I ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    simp only [ofReal_zero, zero_mul, sub_zero, add_re, ofReal_re, zero_re] at hh
    exact (add_pos_of_nonneg_of_pos (euclQuad_nonneg_cov hA k) hw).ne' hh
  unfold wickRealKernel
  have hC : Continuous (fun ε : ℝ => (euclQuad A k : ℂ) + (w : ℂ) - (ε : ℂ) * I) := by
    fun_prop
  exact (continuousAt_const.mul ((hC.continuousAt.pow d).inv₀ (pow_ne_zero _ hne))).tendsto

/-- Lorentz substitution preserves the Wick polynomial functional at a positive mass gap. -/
theorem integral_eval_lorentzSubst_wickArg_real {A : Matrix (Fin l) (Fin l) ℝ}
    (hA : A.PosDef) {w : ℝ} (hw : 0 < w) (hS : IsSpinLift L S T)
    (P : MvPolynomial (Fin l × Fin 4) ℂ) {d : ℕ} (hd : P.totalDegree + 4 * l < 2 * d) :
    (∫ k : Fin l → Fin 4 → ℝ, eval (wickArg k) (lorentzSubst L P) *
      (((euclQuad A k : ℂ) + (w : ℂ)) ^ d)⁻¹) =
    ∫ k : Fin l → Fin 4 → ℝ, eval (wickArg k) P *
      (((euclQuad A k : ℂ) + (w : ℂ)) ^ d)⁻¹ := by
  have hd' := (Nat.add_le_add_right (totalDegree_lorentzSubst_le L P) _).trans_lt hd
  have h₁ := tendsto_wickRealKernel hA hw (lorentzSubst L P) hd'
  have h₂ := tendsto_wickRealKernel hA hw P hd
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∫ k, wickRealKernel A w ε (lorentzSubst L P) d k) =
        ∫ k, wickRealKernel A w ε P d k := by
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with ε hε
    have hwε : ((w : ℂ) - (ε : ℂ) * I).im < 0 := by simpa using (neg_neg_of_pos hε)
    simpa only [wickRealKernel, add_sub_assoc] using
      integral_eval_lorentzSubst_wickArg hA hwε (wickCovMetric_map hS) P hd
  simpa only [wickRealKernel, ofReal_zero, zero_mul, sub_zero] using
    tendsto_nhds_unique h₁ (h₂.congr' (he.mono fun _ h => h.symm))

private noncomputable def shiftedPoly (P : MvPolynomial (Fin l × Fin 4) ℂ)
    (σ : Fin l → Fin 4 → ℝ) : MvPolynomial (Fin l × Fin 4) ℂ :=
  eval₂Hom C (fun j => X j - C (σ j.1 j.2 : ℂ)) P

private theorem eval_shiftedPoly (P : MvPolynomial (Fin l × Fin 4) ℂ)
    (σ : Fin l → Fin 4 → ℝ) (q : Fin l × Fin 4 → ℂ) :
    eval q (shiftedPoly P σ) = eval (fun j => q j - (σ j.1 j.2 : ℂ)) P := by
  change eval q (eval₂ C (fun j => X j - C (σ j.1 j.2 : ℂ)) P) = _
  rw [← eval_assoc]
  change eval (fun j => eval q (X j - C (σ j.1 j.2 : ℂ))) P = _
  simp only [map_sub, eval_X, eval_C]

private theorem degree_shiftedPoly (P : MvPolynomial (Fin l × Fin 4) ℂ)
    (σ : Fin l → Fin 4 → ℝ) : (shiftedPoly P σ).totalDegree ≤ P.totalDegree := by
  refine totalDegree_eval₂Hom_le_loopWick P _ fun j => ?_
  exact (totalDegree_sub_C_le _ _).trans_eq (totalDegree_X j)

theorem loopParamEval_lorentzSubst (P : MvPolynomial (Fin l × Fin 4) ℂ)
    (k : Fin l → Fin 4 → ℝ) :
    loopParamEval (lorentzSubst L P) k = loopParamEval P (fun i => L *ᵥ k i) := by
  simp only [loopParamEval, eval_lorentzSubst, Matrix.mulVec, dotProduct, ofReal_sum, ofReal_mul]

/-- Covariance of a completed-square parametric value under substitution of its numerator. -/
theorem pvL_map_of_eval (hS : IsSpinLift L S T)
    (a : Fin (n + 1) → Fin l → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ) (M : Fin (n + 1) → ℝ)
    (P Q : MvPolynomial (Fin l × Fin 4) ℂ)
    (hspan : ∀ y : Fin l → ℝ, (∀ i, ∑ s, a i s * y s = 0) → y = 0)
    (hgap : ∀ x ∈ simplexSet n, symanzikU a (simplexPoint x) ≠ 0 →
      0 < symanzikV a p M (simplexPoint x))
    (hdeg : P.totalDegree + 4 * l < 2 * (n + 1))
    (he : ∀ k, loopParamEval P (fun i => L *ᵥ k i) = loopParamEval Q k) :
    pvL a (fun i => L *ᵥ p i) M P = pvL a p M Q := by
  unfold pvL
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_posDef_loopParam a hspan] with x hx
  let σ := loopParamShift a p x
  let σ' := loopParamShift a (fun i => L *ᵥ p i) x
  have hσ (i) : σ' i = L *ᵥ σ i := loopParamShift_map a p x i
  have hP : lorentzSubst L (shiftedPoly P σ') = shiftedPoly Q σ := by
    refine loopParamEval_ext fun k => ?_
    have hf (k : Fin l → Fin 4 → ℝ) (R : MvPolynomial (Fin l × Fin 4) ℂ) (s) :
        loopParamEval (shiftedPoly R s) k = loopParamEval R (k - s) := by
      simp only [loopParamEval, eval_shiftedPoly, Pi.sub_apply, ofReal_sub]
    rw [loopParamEval_lorentzSubst, hf, hf, ← he]
    congr 1
    funext i
    rw [Pi.sub_apply, Pi.sub_apply, hσ, Matrix.mulVec_sub]
  have hi := integral_eval_lorentzSubst_wickArg_real hx.2
    (hgap x hx.1 hx.2.det_pos.ne') hS (shiftedPoly P σ')
    ((Nat.add_le_add_right (degree_shiftedPoly P _) _).trans_lt hdeg)
  rw [hP] at hi
  congr 1
  simpa only [euclNumeratorKernelLoopParam, ofReal_zero, zero_mul, sub_zero, symanzikV_map hS,
    eval_shiftedPoly, σ, σ'] using hi.symm

/-- Scalar multiplication commutes with the parametric integral. -/
theorem pvL_C_mul_cov (a : Fin (n + 1) → Fin l → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (M : Fin (n + 1) → ℝ) (c : ℂ) (P : MvPolynomial (Fin l × Fin 4) ℂ) :
    pvL a p M (C c * P) = c * pvL a p M P := by
  simp only [pvL, euclNumeratorKernelLoopParam, map_mul, eval_C, mul_assoc,
    integral_const_mul]
  ring

/-- Finite linearity of the parametric integral under absolute integrability of its terms. -/
theorem pvL_finsetSum_cov {ι : Type*} (a : Fin (n + 1) → Fin l → ℝ)
    (p : Fin (n + 1) → Fin 4 → ℝ) (M : Fin (n + 1) → ℝ)
    (s : Finset ι) (P : ι → MvPolynomial (Fin l × Fin 4) ℂ)
    (hi : ∀ i ∈ s, Integrable (fun z : (Fin n → ℝ) × (Fin l → Fin 4 → ℝ) =>
      euclNumeratorKernelLoopParam a p M (P i) 0 z.1 z.2)
      ((volume.restrict (simplexSet n)).prod volume)) :
    pvL a p M (∑ i ∈ s, P i) = ∑ i ∈ s, pvL a p M (P i) := by
  let μ := volume.restrict (simplexSet n)
  let F (R : MvPolynomial (Fin l × Fin 4) ℂ) (z : (Fin n → ℝ) × (Fin l → Fin 4 → ℝ)) :=
    euclNumeratorKernelLoopParam a p M R 0 z.1 z.2
  have hF : F (∑ i ∈ s, P i) = fun z => ∑ i ∈ s, F (P i) z := by
    funext z
    simp only [F, euclNumeratorKernelLoopParam, map_sum, Finset.sum_mul]
  have hsum : Integrable (F (∑ i ∈ s, P i)) (μ.prod volume) := by
    rw [hF]
    exact integrable_finsetSum _ hi
  have hval (R) (hR : Integrable (F R) (μ.prod volume)) :
      pvL a p M R = (n.factorial : ℂ) * I ^ l * ∫ z, F R z ∂μ.prod volume := by
    unfold pvL
    rw [integral_prod _ hR, integral_const_mul, mul_assoc]
  rw [hval _ hsum, hF, integral_finsetSum s hi, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi' => (hval _ (hi i hi')).symm

end QED.ChainProof.SetDCov

end
