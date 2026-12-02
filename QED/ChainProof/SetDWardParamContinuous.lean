/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardParamFactorized
import QED.ChainProof.SetDWardParamUniformGrowth
import QED.ChainProof.SetDWardParamEuclidean
import QED.ChainProof.SetDWardParamFeynman
import QED.ChainProof.SetDWardParamPositiveProducts
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Continuity of regulator-free factorized parametric values -/

public section

open Complex Matrix MeasureTheory Filter MvPolynomial
open scoped Topology
open QED.ChainProof.SetALinkV
open QED.TwoLoop.JointIntegralInvariance
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexPoint simplexSet simplexPoint_mem_stdSimplex)

namespace QED.ChainProof.SetDWard

private theorem sd_continuousAt_paramShift {n : ℕ} (a : Fin (n + 1) → Fin 3 → ℝ)
    (p : ℝ → Fin (n + 1) → Fin 4 → ℝ) (hp : ContinuousAt p 0) (x : Fin n → ℝ)
    (s : Fin 3) (μ : Fin 4) :
    ContinuousAt (fun Q => loopParamShift a (p Q) x s μ) 0 := by
  have hp' (i : Fin (n + 1)) (ν : Fin 4) :
      ContinuousAt (fun Q => p Q i ν) 0 :=
    (continuous_apply ν).continuousAt.comp ((continuous_apply i).continuousAt.comp hp)
  have he : (fun Q => loopParamShift a (p Q) x s μ) = fun Q =>
      ((symanzikMatrix a (simplexPoint x))⁻¹ *ᵥ
        coefVec a (simplexPoint x) (fun i => p Q i μ)) s := by
    induction μ using Fin.cases <;> rfl
  change ContinuousAt ((fun Q => loopParamShift a (p Q) x s μ)) 0
  rw [he]
  simp only [mulVec, dotProduct, coefVec]
  fun_prop

private theorem sd_continuousAt_paramV {n : ℕ} (a : Fin (n + 1) → Fin 3 → ℝ)
    (p : ℝ → Fin (n + 1) → Fin 4 → ℝ) (hp : ContinuousAt p 0)
    (M z : Fin (n + 1) → ℝ) :
    ContinuousAt (fun Q => symanzikV a (p Q) M z) 0 := by
  have hp' (i : Fin (n + 1)) (ν : Fin 4) :
      ContinuousAt (fun Q => p Q i ν) 0 :=
    (continuous_apply ν).continuousAt.comp ((continuous_apply i).continuousAt.comp hp)
  simp only [symanzikV, symanzikVector, QED.Integration.TwoLoop.minkowski_dot_eq]
  fun_prop

private theorem sd_continuousAt_paramEval {n : ℕ} (a : Fin (n + 1) → Fin 3 → ℝ)
    (p : ℝ → Fin (n + 1) → Fin 4 → ℝ) (hp : ContinuousAt p 0)
    (P : Fin (n + 1) → MvPolynomial (Fin 4) ℂ) (C : ℂ)
    (x : Fin n → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) :
    ContinuousAt (fun Q => eval (fun j => wickArg ℓ j - (loopParamShift a (p Q) x j.1 j.2 : ℂ))
      (sdProductPoly a (p Q) P C)) 0 := by
  simp only [sd_productPoly_eval]
  refine continuousAt_const.mul (tendsto_finsetProd _ fun i _ =>
    (P i).continuous_eval.continuousAt.comp (continuousAt_pi.mpr fun μ => ?_))
  have hs (s : Fin 3) : ContinuousAt (fun Q => loopParamShift a (p Q) x s μ) 0 :=
    sd_continuousAt_paramShift a p hp x s μ
  have hp' : ContinuousAt (fun Q => p Q i μ) 0 :=
    (continuous_apply μ).continuousAt.comp ((continuous_apply i).continuousAt.comp hp)
  simp only [sdComplexLine]
  fun_prop

private theorem sd_integrable_paramUniformMajorant {n k : ℕ}
    (a : Fin (n + 1) → Fin 3 → ℤ) (b : Fin k → Fin 3 → ℤ) (cls : Fin (n + 1) → Fin k)
    (hr : ∀ i, a i = b (cls i) ∨ a i = -b (cls i)) (d : Fin (n + 1) → ℕ)
    (hd₂ : ∀ i, d i ≤ 2) (hCrit : BasisCrit b (fun j => mergeE cls (fun i => 2 - d i) j * 3) 13)
    {c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K) :
    Integrable (fun z : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      (K * ∏ i, nu (linF (a i) z.2) ^ d i) *
        ((∑ i, simplexPoint z.1 i * (c + ∑ μ, linF (a i) z.2 μ ^ 2)) ^ (n + 1))⁻¹)
      ((volume.restrict (simplexSet n)).prod volume) := by
  have hDecay : Integrable (majF (E := Fin 4 → ℝ) a (fun i => 2 - d i)) := by
    rw [funext (majF_merge a (fun i => 2 - d i) b cls hr)]
    refine sd_integrable_majF_of_triple_allocation b _ 13 hCrit ?_ (by norm_num)
    intro T hT
    have hc : |(T.det : ℝ)| = 1 := by exact_mod_cast hT
    rw [det_matrixAct_pi, abs_pow, hc, one_pow]
  let D (i : Fin (n + 1)) (ℓ : Fin 3 → Fin 4 → ℝ) := c + ∑ μ, linF (a i) ℓ μ ^ 2
  let N (ℓ : Fin 3 → Fin 4 → ℝ) := K * ∏ i, nu (linF (a i) ℓ) ^ d i
  have hD (i) : Continuous (D i) := continuous_const.add
    (continuous_finsetSum _ fun μ _ => ((continuous_apply μ).comp (continuous_linF (a i))).pow _)
  have hDpos (i) (ℓ) : 0 < D i ℓ := by dsimp [D]; positivity
  have hN : Continuous N := continuous_const.mul (continuous_finsetProd _ fun i _ =>
    (continuous_const.add (continuous_linF (a i)).norm).pow _)
  have hn (ℓ) : 0 ≤ N ℓ :=
    mul_nonneg hK (Finset.prod_nonneg fun i _ => pow_nonneg (nu_pos (linF (a i) ℓ)).le _)
  refine sd_integrable_positive_simplex_majorant volume D N hDpos hn ?_ ?_
  · refine (hN.measurable.comp measurable_snd).mul ?_
    exact ((Finset.measurable_sum _ fun i _ =>
      ((QED.Integration.TwoLoop.continuous_simplexPoint i).measurable.comp measurable_fst).mul
        ((hD i).measurable.comp measurable_snd)).pow_const _).inv
  · have h := sd_integrable_positive_lines a d (fun _ => 1) D
      (fun i => (hD i).measurable) hDpos (fun _ => 2 * (1 + c⁻¹))
      (fun i ℓ => sd_radial_square_le_euclidean _ hc)
      (by simpa only [mul_one] using hd₂) (by simpa only [mul_one] using hDecay)
    simpa only [N, pow_one, ← mul_assoc] using h.const_mul K

/-- A common Symanzik gap and a common graph allocation give continuity of the
regulator-free parametric value as the external offsets vary near the soft point. -/
theorem sd_continuousAt_factorized_pvL {n k : ℕ} (a : Fin (n + 1) → Fin 3 → ℤ)
    (b : Fin k → Fin 3 → ℤ) (cls : Fin (n + 1) → Fin k)
    (hr : ∀ i, a i = b (cls i) ∨ a i = -b (cls i))
    (p : ℝ → Fin (n + 1) → Fin 4 → ℝ) (hp : ContinuousAt p 0) (M : Fin (n + 1) → ℝ)
    (P : Fin (n + 1) → MvPolynomial (Fin 4) ℂ) (C₀ : ℂ) (d : Fin (n + 1) → ℕ)
    (hd : ∀ i, (P i).totalDegree ≤ d i) (hd₂ : ∀ i, d i ≤ 2)
    (hCrit : BasisCrit b (fun j => mergeE cls (fun i => 2 - d i) j * 3) 13)
    (hspan : ∀ y : Fin 3 → ℝ, (∀ i, ∑ s, (a i s : ℝ) * y s = 0) → y = 0)
    {c : ℝ} (hc : 0 < c)
    (hV : ∀ᶠ Q in 𝓝 0, ∀ x ∈ simplexSet n,
      symanzikU (fun i s => (a i s : ℝ)) (simplexPoint x) ≠ 0 →
      c ≤ symanzikV (fun i s => (a i s : ℝ)) (p Q) M (simplexPoint x)) :
    let α : Fin (n + 1) → Fin 3 → ℝ := fun i s => (a i s : ℝ)
    ContinuousAt (fun Q => pvL α (p Q) M (sdProductPoly α (p Q) P C₀)) 0 := by
  let α : Fin (n + 1) → Fin 3 → ℝ := fun i s => (a i s : ℝ)
  let μ := volume.restrict (simplexSet n)
  let F (Q : ℝ) (z : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ)) :=
    euclNumeratorKernelLoopParam α (p Q) M (sdProductPoly α (p Q) P C₀) 0 z.1 z.2
  let B := ‖p 0‖ + 1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hpB : ∀ᶠ Q in 𝓝 0, ‖p Q‖ < B :=
    hp.norm.eventually (gt_mem_nhds (show ‖p 0‖ < B by dsimp [B]; linarith))
  obtain ⟨C, hC, hGrowth⟩ := sd_exists_uniform_eucl_line_growth a B hB
  let K := ‖C₀‖ * ∏ i, (∑ e ∈ (P i).support, ‖(P i).coeff e‖) * C ^ d i
  have hK : 0 ≤ K := by
    have hC₀ : 0 ≤ C := zero_le_one.trans hC
    dsimp [K]
    positivity
  let N (ℓ : Fin 3 → Fin 4 → ℝ) := K * ∏ i, nu (linF (a i) ℓ) ^ d i
  have hN (ℓ) : 0 ≤ N ℓ := mul_nonneg hK (Finset.prod_nonneg fun i _ =>
    pow_nonneg (nu_pos (linF (a i) ℓ)).le _)
  let A (x : Fin n → ℝ) := symanzikMatrix α (simplexPoint x)
  let R (z : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ)) := euclQuad (A z.1) z.2
  let G (z : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ)) :=
    N z.2 * ((∑ i, simplexPoint z.1 i * (c + ∑ μ, linF (a i) z.2 μ ^ 2)) ^ (n + 1))⁻¹
  have hG : Integrable G (μ.prod volume) :=
    sd_integrable_paramUniformMajorant a b cls hr d hd₂ hCrit hc hK
  have hPD : ∀ᵐ z ∂(μ.prod (volume : Measure (Fin 3 → Fin 4 → ℝ))),
      z.1 ∈ simplexSet n ∧ (A z.1).PosDef :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (ae_posDef_loopParam α hspan)
  have hR (z : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ)) (hz : z.1 ∈ simplexSet n) :
      0 ≤ R z := by
    rw [show R z = _ from sd_euclQuad_eq_weighted_lineSquares α (simplexPoint z.1) z.2]
    exact Finset.sum_nonneg fun i _ => mul_nonneg ((simplexPoint_mem_stdSimplex hz).1 i)
      (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hbound : ∀ᶠ Q in 𝓝 0, ∀ᵐ z ∂(μ.prod volume), ‖F Q z‖ ≤ G z := by
    filter_upwards [hpB, hV] with Q hbQ hVQ
    filter_upwards [hPD] with z ⟨hz, hA⟩
    obtain ⟨hz₀, hz₁⟩ := simplexPoint_mem_stdSimplex hz
    have he (i : Fin (n + 1)) (ν : Fin 4) : linF (a i) z.2 ν = ∑ s, α i s * z.2 s ν := by
      simp [linF, α, Finset.sum_apply]
    have hGe : G z = N z.2 * ((R z + c) ^ (n + 1))⁻¹ := by
      simp only [G, he, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hz₁, one_mul,
        R, A, sd_euclQuad_eq_weighted_lineSquares, add_comm]
    have hb (i : Fin (n + 1)) (ν : Fin 4) : |p Q i ν| ≤ B :=
      (Real.norm_eq_abs _ ▸ (norm_le_pi_norm (p Q i) ν).trans (norm_le_pi_norm (p Q) i)).trans
        hbQ.le
    have hEval := sd_productPoly_eval_bound α (p Q) P C₀ _ d hd C hC _ (fun i => one_le_nu _)
      (hGrowth (p Q) hb z.1 hz₀ hA.det_pos.ne' z.2)
    have hgap := hVQ z.1 hz hA.det_pos.ne'
    have hpos : 0 < R z + c := add_pos_of_nonneg_of_pos (hR z hz) hc
    have hRV : 0 ≤ R z + symanzikV α (p Q) M (simplexPoint z.1) := by linarith
    simp only [F, euclNumeratorKernelLoopParam, ofReal_zero, zero_mul, sub_zero, norm_mul,
      norm_inv, norm_pow, ← ofReal_add, norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤
        euclQuad (symanzikMatrix α (simplexPoint z.1)) z.2 +
          symanzikV α (p Q) M (simplexPoint z.1) from hRV), hGe]
    exact mul_le_mul hEval (inv_anti₀ (by positivity)
      (pow_le_pow_left₀ hpos.le (add_le_add_right hgap _) _))
      (by positivity) (hN z.2)
  have hmeas (Q : ℝ) : AEStronglyMeasurable (F Q) (μ.prod volume) :=
    (sd_measurable_euclNumeratorKernel α (p Q) M (sdProductPoly α (p Q) P C₀)
      0).aestronglyMeasurable
  have hdct : Tendsto (fun Q => ∫ z, F Q z ∂μ.prod volume) (𝓝 0)
      (𝓝 (∫ z, F 0 z ∂μ.prod volume)) := by
    refine tendsto_integral_filter_of_dominated_convergence G
      (Eventually.of_forall hmeas) hbound hG ?_
    filter_upwards [hPD] with z ⟨hz, hA⟩
    have hg := hV.self_of_nhds z.1 hz hA.det_pos.ne'
    have hn : (↑(R z) : ℂ) + ↑(symanzikV α (p 0) M (simplexPoint z.1)) ≠ 0 := by
      intro h
      have hh := congrArg Complex.re h
      simp only [add_re, ofReal_re, zero_re] at hh
      linarith [hR z hz]
    have h : ContinuousAt (fun Q => F Q z) 0 := by
      simp only [F, euclNumeratorKernelLoopParam, ofReal_zero, zero_mul, sub_zero]
      exact (sd_continuousAt_paramEval α p hp P C₀ z.1 z.2).mul
        ((continuousAt_const.add (continuous_ofReal.continuousAt.comp
          (sd_continuousAt_paramV α p hp M (simplexPoint z.1)))).pow _ |>.inv₀ (pow_ne_zero _ hn))
    exact h
  have heq : ∀ᶠ Q in 𝓝 0, (n.factorial : ℂ) * (I ^ 3 * ∫ z, F Q z ∂μ.prod volume) =
      pvL α (p Q) M (sdProductPoly α (p Q) P C₀) := by
    filter_upwards [hbound] with Q hQ
    have hInt : Integrable (F Q) (μ.prod volume) := hG.mono' (hmeas Q) hQ
    unfold pvL
    rw [integral_prod _ hInt, integral_const_mul]
  change Tendsto (fun Q => pvL α (p Q) M (sdProductPoly α (p Q) P C₀)) (𝓝 0)
    (𝓝 (pvL α (p 0) M (sdProductPoly α (p 0) P C₀)))
  rw [← heq.self_of_nhds]
  exact (tendsto_const_nhds.mul (tendsto_const_nhds.mul hdct)).congr' heq

end QED.ChainProof.SetDWard

end
