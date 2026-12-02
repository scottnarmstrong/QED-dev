/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.LoopParamLimit
public import QED.Frozen.TwoLoop.JointEnergyFirstIntegrable
import QED.ChainProof.SetDWardParamSpace
import QED.ChainProof.SetDWardParamEnergyMajorant

/-! # The passage to P2 for one line word -/

public section

open Complex MeasureTheory Set Filter
open scoped Topology
open QED.Integration.LoopParam
open QED.Integration.Feynman (simplexPoint simplexSet simplexComb)

namespace QED.ChainProof.SetDWard

private theorem sd_paramWord_feynman_product {L n : ℕ}
    (a : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (M : Fin (n + 1) → ℝ) (P : MvPolynomial (Fin L × Fin 4) ℂ)
    {ε : ℝ} (hε : 0 < ε)
    (v : Fin L → Fin 3 → ℝ) (t : Fin L → ℝ) :
      loopParamEval P (loopMomenta t v) * ∏ i, (lineDenom a p M ε i (loopMomenta t v))⁻¹ =
        (n.factorial : ℂ) * ∫ x in simplexSet n,
          energyNumeratorKernelLoopParam a p M P ε x t v := by
  have h := QED.Integration.Feynman.prod_inv_eq_factorial_mul_integral_simplex
    (a := fun i => lineDenom a p M ε i (loopMomenta t v)) (fun i => by
      simp only [lineDenom, sub_im, ofReal_im, mul_im, ofReal_re, I_im, I_re,
        mul_one, mul_zero, add_zero, zero_sub]
      exact neg_lt_zero.mpr hε)
  rw [h]
  simp only [paramDenomLoopParam, energyNumeratorKernelLoopParam, integral_const_mul]
  ring

private theorem sd_integrable_energyFirst_of_mixed {L n : ℕ}
    (a : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (M : Fin (n + 1) → ℝ) (P : MvPolynomial (Fin L × Fin 4) ℂ)
    {ε : ℝ} (hε : 0 < ε)
    (hEnergy : ∀ᵐ v : Fin L → Fin 3 → ℝ, Integrable
      (fun z : (Fin n → ℝ) × (Fin L → ℝ) =>
        energyNumeratorKernelLoopParam a p M P ε z.1 z.2 v)
      ((volume.restrict (simplexSet n)).prod volume))
    (hSpace : Integrable
      (fun z : (Fin n → ℝ) × (Fin L → Fin 3 → ℝ) =>
        energyNumeratorValueLoopParam a p M P ε z.1 z.2)
      ((volume.restrict (simplexSet n)).prod volume)) :
    Integrable (fun v : Fin L → Fin 3 → ℝ => ∫ t : Fin L → ℝ,
      loopParamEval P (loopMomenta t v) * ∏ i, (lineDenom a p M ε i (loopMomenta t v))⁻¹) := by
  refine (hSpace.integral_prod_right.const_mul (n.factorial : ℂ)).congr ?_
  filter_upwards [hEnergy] with v hv

  simp only [sd_paramWord_feynman_product a p M P hε,
    integral_const_mul, energyNumeratorValueLoopParam]
  rw [integral_integral_swap
    (f := fun x t => energyNumeratorKernelLoopParam a p M P ε x t v) hv]

/-- The regulator limit for a word once its positive-line majorants and mass gap are proved. -/
theorem sd_paramWord_limit_and_integrable {L n : ℕ}
    (a : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (M : Fin (n + 1) → ℝ) (P : MvPolynomial (Fin L × Fin 4) ℂ)
    (hdeg : P.totalDegree + 4 * L < 2 * (n + 1))
    (hspan : ∀ y : Fin L → ℝ, (∀ i, ∑ s, a i s * y s = 0) → y = 0)
    {c : ℝ} (hc : 0 < c)
    (hV : ∀ x ∈ simplexSet n, symanzikU a (simplexPoint x) ≠ 0 →
      c ≤ symanzikV a p M (simplexPoint x))
    (hDom : Integrable (fun z : (Fin n → ℝ) × (Fin L → Fin 4 → ℝ) =>
      euclNumeratorMajorantLoopParam a p P c z.1 z.2)
      ((volume.restrict (simplexSet n)).prod volume))
    (hEnergy : ∀ v : Fin L → Fin 3 → ℝ, ∃ N : (Fin L → ℝ) → ℝ, Measurable N ∧
      (∀ t, ‖loopParamEval P (loopMomenta t v)‖ ≤ N t) ∧
      Integrable (fun t => N t * ∏ i, (1 + (∑ s, a i s * t s + p i 0) ^ 2)⁻¹)) :
    (∀ ε : ℝ, 0 < ε → QED.TwoLoop.jointEnergyFirstIntegrable L
      (fun ℓ => loopParamEval P ℓ * ∏ i, (lineDenom a p M ε i ℓ)⁻¹)) ∧
    Tendsto (fun ε : ℝ => QED.TwoLoop.jointEnergyFirstIntegral L
      (fun ℓ => loopParamEval P ℓ * ∏ i, (lineDenom a p M ε i ℓ)⁻¹))
      (𝓝[>] 0) (𝓝 (pvL a p M P)) := by
  have hE (ε : ℝ) (hε : 0 < ε) (v : Fin L → Fin 3 → ℝ) : Integrable
      (fun z : (Fin n → ℝ) × (Fin L → ℝ) =>
        energyNumeratorKernelLoopParam a p M P ε z.1 z.2 v)
      ((volume.restrict (simplexSet n)).prod volume) := by
    obtain ⟨N, hN, hEval, hProd⟩ := hEnergy v
    exact sd_integrable_energyNumeratorKernel_of_positive_product a p M P hε v N hN hEval hProd
  have hS (ε : ℝ) (hε : 0 < ε) := sd_integrable_energyNumeratorValue_of_euclMajorant a p M P hε
    (by omega : P.totalDegree + L < 2 * (n + 1)) hspan hc hV hDom
  have hPos : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioi 0 := self_mem_nhdsWithin
  have hOuter (ε : ℝ) (hε : 0 < ε) :=
    sd_integrable_energyFirst_of_mixed a p M P hε
      (Eventually.of_forall (hE ε hε)) (hS ε hε)
  constructor
  · intro ε hε
    refine ⟨fun v => ?_, hOuter ε hε⟩
    exact ((hE ε hε v).integral_prod_right.const_mul (n.factorial : ℂ)).congr
      (Eventually.of_forall fun t => (sd_paramWord_feynman_product a p M P hε v t).symm)
  · exact tendsto_jointEnergyFirstIntegral_eval_prod_inv_lineDenom_of_integrable
      a p M P hdeg hspan (hPos.mono fun ε hε => hOuter ε hε)
      (hPos.mono fun ε hε => Eventually.of_forall (hE ε hε))
      (hPos.mono fun ε hε => hS ε hε) hc hV hDom

end QED.ChainProof.SetDWard

end
