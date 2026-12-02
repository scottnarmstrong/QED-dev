/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardParamFactorized
public import QED.ChainProof.SetALinkIntVMaj
import QED.ChainProof.SetDWardParamEuclidean
import QED.ChainProof.SetDWardParamGrowth
import QED.ChainProof.SetDWardParamPositiveProducts
import QED.ChainProof.SetDWardParamTransfer
public import QED.ChainProof.SetDCovParam

/-! # Absolute convergence for the finite spin sums in the parametric vertex -/

public section

open Complex Matrix MeasureTheory MvPolynomial
open QED.Integration.LoopParam
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.LoopWick (euclQuad)
open QED.ChainProof.SetDWard QED.ChainProof.SetALinkV
open QED.TwoLoop.JointIntegralInvariance

namespace QED.ChainProof.SetDCov

/-- Power counting and a positive gap give absolute convergence of the unregulated factorized
Euclidean kernel, before integration in the simplex and loop variables. -/
theorem sd_cov_integrable_factorized {n m : ℕ} (a : Fin (n + 1) → Fin 3 → ℤ)
    (b : Fin m → Fin 3 → ℤ) (cls : Fin (n + 1) → Fin m)
    (hr : ∀ i, a i = b (cls i) ∨ a i = -b (cls i))
    (p : Fin (n + 1) → Fin 4 → ℝ) (M : Fin (n + 1) → ℝ)
    (P : Fin (n + 1) → MvPolynomial (Fin 4) ℂ) (C₀ : ℂ) (d : Fin (n + 1) → ℕ)
    (hd : ∀ i, (P i).totalDegree ≤ d i) (hd₂ : ∀ i, d i ≤ 2)
    (hCrit : BasisCrit b (fun x => mergeE cls (fun i => 2 - d i) x * 3) 13)
    (hspan : ∀ y : Fin 3 → ℝ, (∀ i, ∑ s, (a i s : ℝ) * y s = 0) → y = 0)
    {c : ℝ} (hc : 0 < c)
    (hV : ∀ x ∈ simplexSet n, symanzikU (fun i s => (a i s : ℝ)) (simplexPoint x) ≠ 0 →
      c ≤ symanzikV (fun i s => (a i s : ℝ)) p M (simplexPoint x)) :
    let α : Fin (n + 1) → Fin 3 → ℝ := fun i s => (a i s : ℝ)
    Integrable (fun z : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      euclNumeratorKernelLoopParam α p M (sdProductPoly α p P C₀) 0 z.1 z.2)
      ((volume.restrict (simplexSet n)).prod volume) := by
  let α : Fin (n + 1) → Fin 3 → ℝ := fun i s => (a i s : ℝ)
  let Q := sdProductPoly α p P C₀
  let e (i : Fin (n + 1)) := 2 - d i
  have hDecay : Integrable (majF (E := Fin 4 → ℝ) a e) := by
    rw [funext (majF_merge a e b cls hr)]
    refine sd_integrable_majF_of_triple_allocation b _ 13 hCrit ?_ (by norm_num)
    intro T hT
    have h : |(T.det : ℝ)| = 1 := by exact_mod_cast hT
    rw [det_matrixAct_pi, abs_pow, h, one_pow]
  obtain ⟨C, hC, hGrowth⟩ := sd_exists_eucl_line_growth a p
  let K := ‖C₀‖ * ∏ i, (∑ s ∈ (P i).support, ‖(P i).coeff s‖) * C ^ d i
  have hK : 0 ≤ K := mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ =>
    mul_nonneg (Finset.sum_nonneg fun s _ => norm_nonneg _) (pow_nonneg (by positivity) _))
  let N (k : Fin 3 → Fin 4 → ℝ) := K * ∏ i, nu (linF (a i) k) ^ d i
  have hN : Continuous N := continuous_const.mul (continuous_finsetProd _ fun i _ =>
    (continuous_const.add (continuous_linF (E := Fin 4 → ℝ) (a i)).norm).pow _)
  have hN₀ (k) : 0 ≤ N k := mul_nonneg hK
    (Finset.prod_nonneg fun i _ => pow_nonneg (nu_pos (linF (a i) k)).le _)
  have hDom : Integrable (fun z : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      euclNumeratorMajorantLoopParam α p Q c z.1 z.2)
      ((volume.restrict (simplexSet n)).prod volume) := by
    refine sd_integrable_euclMajorant_of_positive_product α p Q hc N hN.measurable hN₀
      ?_ hspan ?_
    · intro x hx hU k
      exact sd_productPoly_eval_bound α p P C₀ _ d hd C hC _ (fun i => one_le_nu _)
        (hGrowth x (simplexPoint_mem_stdSimplex hx).1 hU k)
    · let D (i : Fin (n + 1)) (k : Fin 3 → Fin 4 → ℝ) :=
        c + ∑ μ, linF (a i) k μ ^ 2
      have hD (i) : Measurable (D i) := by
        apply Continuous.measurable
        exact continuous_const.add (continuous_finsetSum _ fun μ _ =>
          ((continuous_apply μ).comp (continuous_linF (a i))).pow _)
      have hDpos (i) (k) : 0 < D i k :=
        add_pos_of_pos_of_nonneg hc (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have h := sd_integrable_positive_lines a d (fun _ => 1) D hD hDpos
        (fun _ => 2 * (1 + c⁻¹)) (fun _ _ => sd_radial_square_le_euclidean _ hc)
        (by simpa only [mul_one] using hd₂) (by simpa only [mul_one, e] using hDecay)
      have he (k : Fin 3 → Fin 4 → ℝ) (i : Fin (n + 1)) (μ : Fin 4) :
          linF (a i) k μ = ∑ s, α i s * k s μ := by
        simp [linF, α, Finset.sum_apply]
      simpa only [N, pow_one, D, he, ← mul_assoc] using h.const_mul K
  change Integrable (fun z : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
    euclNumeratorKernelLoopParam α p M Q 0 z.1 z.2) _
  refine hDom.mono' ?_ ?_
  · exact (sd_measurable_euclNumeratorKernel α p M Q 0).aestronglyMeasurable
  · have hae : ∀ᵐ z ∂((volume.restrict (simplexSet n)).prod
        (volume : Measure (Fin 3 → Fin 4 → ℝ))),
        z.1 ∈ simplexSet n ∧ (symanzikMatrix α (simplexPoint z.1)).PosDef :=
      Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (ae_posDef_loopParam α hspan)
    filter_upwards [hae] with z hz
    obtain ⟨hz0, hz1⟩ := simplexPoint_mem_stdSimplex hz.1
    have hQ : 0 ≤ euclQuad (symanzikMatrix α (simplexPoint z.1)) z.2 := by
      rw [sd_euclQuad_eq_weighted_lineSquares]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hz0 i)
        (Finset.sum_nonneg fun μ _ => sq_nonneg _)
    have hv := hV z.1 hz.1 hz.2.det_pos.ne'
    have hpos : 0 < euclQuad (symanzikMatrix α (simplexPoint z.1)) z.2 + c := by positivity
    have hle : euclQuad (symanzikMatrix α (simplexPoint z.1)) z.2 + c ≤
        euclQuad (symanzikMatrix α (simplexPoint z.1)) z.2 +
          symanzikV α p M (simplexPoint z.1) := add_le_add_right hv _
    simp only [euclNumeratorKernelLoopParam, euclNumeratorMajorantLoopParam, ofReal_zero,
      zero_mul, sub_zero, norm_mul, norm_inv, norm_pow, ← ofReal_add, norm_real,
      Real.norm_of_nonneg (hpos.le.trans hle)]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hpos _) (pow_le_pow_left₀ hpos.le hle _))
      (norm_nonneg _)

end QED.ChainProof.SetDCov

end
