/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardParamPolynomials
public import QED.ChainProof.SetDWardParamPower
public import QED.Integration.LoopParamLimit
public import QED.Frozen.TwoLoop.JointEnergyFirstIntegrable
import QED.ChainProof.SetDWardParamEuclidean
import QED.ChainProof.SetDWardParamGrowth
import QED.ChainProof.SetDWardParamPositiveProducts
import QED.ChainProof.SetDWardParamTransfer

/-! # Removing the imaginary prescription regulator from a factorized Ward word -/

public section

open Complex MeasureTheory Set Filter MvPolynomial
open scoped Topology
open QED.ChainProof.SetALinkV
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexPoint simplexSet simplexPoint_mem_stdSimplex)
open QED.TwoLoop.JointIntegralInvariance

namespace QED.ChainProof.SetDWard

/-- With the proved mass gap and graph allocation, P2 applies to the factorized polynomial.
Every reciprocal in the list occurs once, so a squared line is supplied as a repeated entry. -/
theorem sd_factorizedWord_limit_and_integrable {n m : ℕ} (a : Fin (n + 1) → Fin 3 → ℤ)
    (b : Fin m → Fin 3 → ℤ) (cls : Fin (n + 1) → Fin m)
    (hr : ∀ i, a i = b (cls i) ∨ a i = -b (cls i))
    (p : Fin (n + 1) → Fin 4 → ℝ) (M : Fin (n + 1) → ℝ)
    (P : Fin (n + 1) → MvPolynomial (Fin 4) ℂ) (C₀ : ℂ) (d : Fin (n + 1) → ℕ)
    (hd : ∀ i, (P i).totalDegree ≤ d i) (hd₂ : ∀ i, d i ≤ 2)
    (hdeg : (∑ i, d i) + 12 < 2 * (n + 1))
    (hCrit : BasisCrit b (fun x => mergeE cls (fun i => 2 - d i) x * 3) 13)
    (hspan : ∀ y : Fin 3 → ℝ, (∀ i, ∑ s, (a i s : ℝ) * y s = 0) → y = 0)
    {c : ℝ} (hc : 0 < c)
    (hV : ∀ x ∈ simplexSet n, symanzikU (fun i s => (a i s : ℝ)) (simplexPoint x) ≠ 0 →
      c ≤ symanzikV (fun i s => (a i s : ℝ)) p M (simplexPoint x)) :
    let α : Fin (n + 1) → Fin 3 → ℝ := fun i s => (a i s : ℝ)
    let Q := sdProductPoly α p P C₀
    (∀ ε : ℝ, 0 < ε → QED.TwoLoop.jointEnergyFirstIntegrable 3
      (fun ℓ => loopParamEval Q ℓ * ∏ i, (lineDenom α p M ε i ℓ)⁻¹)) ∧
    Tendsto (fun ε : ℝ => QED.TwoLoop.jointEnergyFirstIntegral 3
      (fun ℓ => loopParamEval Q ℓ * ∏ i, (lineDenom α p M ε i ℓ)⁻¹))
      (𝓝[>] 0) (𝓝 (pvL α p M Q)) := by
  let α : Fin (n + 1) → Fin 3 → ℝ := fun i s => (a i s : ℝ)
  let Q := sdProductPoly α p P C₀
  let e (i : Fin (n + 1)) := 2 - d i
  have hDecay : Integrable (majF (E := Fin 4 → ℝ) a e) := by
    rw [funext (majF_merge a e b cls hr)]
    refine sd_integrable_majF_of_triple_allocation b _ 13 hCrit ?_ (by norm_num)
    intro T hT
    have hc : |(T.det : ℝ)| = 1 := by exact_mod_cast hT
    rw [det_matrixAct_pi, abs_pow, hc, one_pow]
  have hDecayT : Integrable (majF (E := ℝ) a e) := by
    rw [funext (majF_merge a e b cls hr)]
    refine sd_integrable_majF_of_triple_allocation b _ 13 hCrit ?_ (by norm_num)
    intro T hT
    rw [det_matrixAct_real]
    exact_mod_cast hT
  let K (C : ℝ) : ℝ := ‖C₀‖ * ∏ i, (∑ s ∈ (P i).support, ‖(P i).coeff s‖) * C ^ d i
  have hK (C : ℝ) (hC : 0 ≤ C) : 0 ≤ K C :=
    mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ =>
      mul_nonneg (Finset.sum_nonneg fun s _ => norm_nonneg _) (pow_nonneg hC _))
  have hN {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : ℝ) :
      Continuous (fun ℓ : Fin 3 → E => K C * ∏ i, nu (linF (a i) ℓ) ^ d i) := by
    exact continuous_const.mul (continuous_finsetProd _ fun i _ =>
      (continuous_const.add (continuous_linF (E := E) (a i)).norm).pow _)
  have hD₂ : ∀ i, d i ≤ 2 * (1 : ℕ) := by simpa only [mul_one] using hd₂
  change _ ∧ Tendsto _ _ (𝓝 (pvL α p M Q))
  refine sd_paramWord_limit_and_integrable α p M Q ?_ hspan hc hV ?_ ?_
  · exact lt_of_le_of_lt (Nat.add_le_add_right (sd_productPoly_degree_le α p P C₀ d hd) 12) hdeg
  · obtain ⟨C, hC, hGrowth⟩ := sd_exists_eucl_line_growth a p
    have hC₀ : 0 ≤ C := zero_le_one.trans hC
    refine sd_integrable_euclMajorant_of_positive_product α p Q hc
      (fun ℓ => K C * ∏ i, nu (linF (a i) ℓ) ^ d i) (hN C).measurable
      (fun ℓ => mul_nonneg (hK C hC₀)
        (Finset.prod_nonneg fun i _ => pow_nonneg (nu_pos (linF (a i) ℓ)).le _)) ?_ hspan ?_
    · intro x hx hU ℓ
      exact sd_productPoly_eval_bound α p P C₀ _ d hd C hC _ (fun i => one_le_nu _)
        (hGrowth x (simplexPoint_mem_stdSimplex hx).1 hU ℓ)
    · let D (i : Fin (n + 1)) (ℓ : Fin 3 → Fin 4 → ℝ) :=
        c + ∑ μ, linF (a i) ℓ μ ^ 2
      have hD (i) : Measurable (D i) := by
        apply Continuous.measurable
        exact continuous_const.add (continuous_finsetSum _ fun μ _ =>
          ((continuous_apply μ).comp (continuous_linF (a i))).pow _)
      have hDpos (i) (ℓ) : 0 < D i ℓ := by
        dsimp only [D]
        exact add_pos_of_pos_of_nonneg hc (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have h := sd_integrable_positive_lines a d (fun _ => 1) D hD hDpos
        (fun _ => 2 * (1 + c⁻¹)) (fun i ℓ => sd_radial_square_le_euclidean _ hc) hD₂
        (by simpa only [mul_one, e] using hDecay)
      have he (ℓ : Fin 3 → Fin 4 → ℝ) (i : Fin (n + 1)) (μ : Fin 4) :
          linF (a i) ℓ μ = ∑ s, α i s * ℓ s μ := by
        simp [linF, α, Finset.sum_apply]
      simpa only [pow_one, D, he, ← mul_assoc] using h.const_mul (K C)
  · intro v
    obtain ⟨C, hC, hGrowth⟩ := sd_exists_energy_line_growth a p v
    refine ⟨fun t => K C * ∏ i, nu (linF (a i) t) ^ d i, (hN C).measurable, ?_, ?_⟩
    · intro t
      exact sd_productPoly_eval_bound α p P C₀ _ d hd C hC _ (fun i => one_le_nu _)
        (hGrowth t)
    · let D (i : Fin (n + 1)) (t : Fin 3 → ℝ) :=
        1 + (linF (a i) t + p i 0) ^ 2
      have hD (i) : Measurable (D i) :=
        (continuous_const.add (((continuous_linF (a i)).add continuous_const).pow _)).measurable
      have hDpos (i) (t) : 0 < D i t := by dsimp only [D]; positivity
      have h := sd_integrable_positive_lines a d (fun _ => 1) D hD hDpos
        (fun i => 2 * (1 + |p i 0|) ^ 2) (fun i t => sd_radial_square_le_shifted _ _) hD₂
        (by simpa only [mul_one, e] using hDecayT)
      have he (t : Fin 3 → ℝ) (i : Fin (n + 1)) : linF (a i) t = ∑ s, α i s * t s := by
        simp [linF, α]
      simpa only [pow_one, D, he, ← mul_assoc] using h.const_mul (K C)

end QED.ChainProof.SetDWard

end
