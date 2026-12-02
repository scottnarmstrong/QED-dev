/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.LoopParamNumerator
import QED.ChainProof.SetDWardParamFeynman
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Positive-line majorants for the energy exchange at fixed regulator -/

public section

open MeasureTheory Set Complex Filter
open QED.Integration.LoopParam
open QED.Integration.Feynman (simplexPoint simplexSet simplexPoint_mem_stdSimplex)

namespace QED.ChainProof.SetDWard

private theorem sd_energy_denominator_bound (A B K ε : ℝ) (hB : B ≤ K)
    (hK : 0 ≤ K) (hε : 0 < ε) :
    1 + A ≤ (1 + (1 + K) / ε) * ‖((B - A : ℝ) : ℂ) - (ε : ℂ) * I‖ := by
  let Z := ((B - A : ℝ) : ℂ) - (ε : ℂ) * I
  have hre : Z.re = B - A := by simp [Z]
  have him : Z.im = -ε := by simp [Z, mul_im]
  have hnorm : ε ≤ ‖Z‖ := by
    simpa only [him, abs_neg, abs_of_pos hε] using abs_im_le_norm Z
  have hA : A ≤ K + ‖Z‖ := by
    have := (neg_le_abs Z.re).trans (abs_re_le_norm Z)
    rw [hre] at this
    linarith
  have hscale := mul_le_mul_of_nonneg_left hnorm
    (div_nonneg (by positivity : 0 ≤ 1 + K) hε.le)
  rw [div_mul_cancel₀ _ hε.ne'] at hscale
  change 1 + A ≤ _ * ‖Z‖
  linarith only [hscale, hA, add_mul (1 : ℝ) ((1 + K) / ε) ‖Z‖]

/-- At fixed spatial momenta the affine energy lines give a positive comparison denominator
for the whole parameter simplex. -/
theorem sd_exists_energy_paramDenom_bound {L n : ℕ}
    (a : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (M : Fin (n + 1) → ℝ) {ε : ℝ} (hε : 0 < ε) (v : Fin L → Fin 3 → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ simplexSet n, ∀ t : Fin L → ℝ,
      (∑ i, simplexPoint x i * (1 + (∑ s, a i s * t s + p i 0) ^ 2)) ≤
        C * ‖paramDenomLoopParam a p M ε x t v‖ := by
  let B (i : Fin (n + 1)) := ∑ c : Fin 3, (∑ s, a i s * v s c + p i c.succ) ^ 2 + M i ^ 2
  let K := ∑ i, B i
  have hB (i : Fin (n + 1)) : 0 ≤ B i := by
    exact add_nonneg (Finset.sum_nonneg fun c _ => sq_nonneg _) (sq_nonneg _)
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => hB i
  refine ⟨1 + (1 + K) / ε, by positivity, fun x hx t => ?_⟩
  let z := simplexPoint x
  let A (i : Fin (n + 1)) := (∑ s, a i s * t s + p i 0) ^ 2
  obtain ⟨hz, hz1⟩ := simplexPoint_mem_stdSimplex hx
  have hb : ∑ i, z i * B i ≤ K := by
    calc
      _ ≤ ∑ i, z i * K := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hB j)
          (Finset.mem_univ i)) (hz i)
      _ = K := by rw [← Finset.sum_mul, hz1, one_mul]
  have heq : paramDenomLoopParam a p M ε x t v =
      (((∑ i, z i * B i) - ∑ i, z i * A i : ℝ) : ℂ) - (ε : ℂ) * I := by
    have hcast : ∑ i, (simplexPoint x i : ℂ) = 1 := by exact_mod_cast hz1
    rw [paramDenomLoopParam, QED.Integration.Feynman.simplexComb_eq_sum_simplexPoint]
    simp only [lineDenom_loopMomenta_loopParam, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hcast, one_mul]
    rw [sub_left_inj]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [A, B, z]
    push_cast
    ring
  change ∑ i, z i = 1 at hz1
  change ∑ i, z i * (1 + A i) ≤ _
  simp only [mul_add, Finset.sum_add_distrib, mul_one, hz1, heq]
  exact sd_energy_denominator_bound _ _ _ _ hb hK hε

/-- A positive product bound on the time lines proves P2's mixed energy hypothesis. -/
theorem sd_integrable_energyNumeratorKernel_of_positive_product {L n : ℕ}
    (a : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (M : Fin (n + 1) → ℝ) (P : MvPolynomial (Fin L × Fin 4) ℂ)
    {ε : ℝ} (hε : 0 < ε) (v : Fin L → Fin 3 → ℝ)
    (N : (Fin L → ℝ) → ℝ) (hN : Measurable N)
    (hEval : ∀ t, ‖loopParamEval P (loopMomenta t v)‖ ≤ N t)
    (hProd : Integrable fun t => N t * ∏ i, (1 + (∑ s, a i s * t s + p i 0) ^ 2)⁻¹) :
    Integrable (fun z : (Fin n → ℝ) × (Fin L → ℝ) =>
      energyNumeratorKernelLoopParam a p M P ε z.1 z.2 v)
      ((volume.restrict (simplexSet n)).prod volume) := by
  let D (i : Fin (n + 1)) (t : Fin L → ℝ) := 1 + (∑ s, a i s * t s + p i 0) ^ 2
  have hD (i) (t) : 0 < D i t := by dsimp [D]; positivity
  have hDcont (i) : Continuous (D i) := by unfold D; fun_prop
  have hm : Measurable (fun z : (Fin n → ℝ) × (Fin L → ℝ) =>
      N z.2 * ((∑ i, simplexPoint z.1 i * D i z.2) ^ (n + 1))⁻¹) := by
    refine (hN.comp measurable_snd).mul ?_
    have hcont (i : Fin (n + 1)) : Continuous fun x : Fin n → ℝ => simplexPoint x i :=
      QED.Integration.TwoLoop.continuous_simplexPoint i
    exact (Finset.measurable_sum _ fun i _ =>
      ((hcont i).measurable.comp measurable_fst).mul
        ((hDcont i).measurable.comp measurable_snd)).pow_const _ |>.inv
  have hPos (t) : 0 ≤ N t := (norm_nonneg _).trans (hEval t)
  have hMaj := sd_integrable_positive_simplex_majorant volume D N hD hPos hm hProd
  obtain ⟨C, hC, hbound⟩ := sd_exists_energy_paramDenom_bound a p M hε v
  refine (hMaj.const_mul (C ^ (n + 1))).mono' ?_ ?_
  · have hc : Continuous fun t : Fin L → ℝ => loopParamEval P (loopMomenta t v) := by
      unfold loopParamEval
      apply P.continuous_eval.comp
      refine continuous_pi fun j => ?_
      refine Fin.cases (motive := fun μ =>
        Continuous (fun t : Fin L → ℝ => (loopMomenta t v j.1 μ : ℂ))) ?_ (fun i => ?_) j.2
      · change Continuous fun t : Fin L → ℝ => (t j.1 : ℂ)
        fun_prop
      · change Continuous fun _ : Fin L → ℝ => (v j.1 i : ℂ)
        exact continuous_const
    have hu : Continuous fun z : (Fin n → ℝ) × (Fin L → ℝ) => (z.1, v, z.2) := by
      fun_prop
    exact ((hc.comp continuous_snd).mul
      ((continuous_inv_paramDenom_loopParam a p M hε.ne').comp hu)).aestronglyMeasurable
  · have hae : ∀ᵐ z ∂((volume.restrict (simplexSet n)).prod
        (volume : Measure (Fin L → ℝ))), z.1 ∈ simplexSet n :=
      Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
        (ae_restrict_mem (QED.Integration.Feynman.measurableSet_simplexSet n))
    filter_upwards [hae] with z hz
    let A := ∑ i, simplexPoint z.1 i * D i z.2
    let B := ‖paramDenomLoopParam a p M ε z.1 z.2 v‖
    have hA : 0 < A := sd_positive_simplexDenom _ (fun i => hD i z.2) hz
    have hAB : A ≤ C * B := hbound z.1 hz z.2
    have hB : 0 < B := by
      by_contra! h
      exact (not_le_of_gt hA) (hAB.trans (mul_nonpos_of_nonneg_of_nonpos hC.le h))
    have hInv : (B ^ (n + 1))⁻¹ ≤ C ^ (n + 1) * (A ^ (n + 1))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hA _), inv_mul_eq_div,
        div_le_iff₀ (pow_pos hB _), ← mul_pow]
      exact pow_le_pow_left₀ hA.le hAB _
    simp only [energyNumeratorKernelLoopParam, norm_mul, norm_inv, norm_pow]
    change ‖loopParamEval P (loopMomenta z.2 v)‖ * (B ^ (n + 1))⁻¹ ≤
      C ^ (n + 1) * (N z.2 * (A ^ (n + 1))⁻¹)
    rw [mul_left_comm]
    exact mul_le_mul (hEval _) hInv (by positivity) (hPos _)

end QED.ChainProof.SetDWard

end
