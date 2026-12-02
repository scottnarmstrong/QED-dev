/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.LoopWickEnergyPolynomial
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.MvPolynomial

/-! The joint energy-first Wick identity and convergence of its successive integrals. -/

public section

open Complex Matrix MeasureTheory MvPolynomial
open scoped Real

namespace QED.Integration.LoopWick

open QED.Integration.Spatial (quadForm)

private noncomputable def loopWick_slicePoly {L : ℕ} (v : Fin L → Fin 3 → ℝ)
    (P : MvPolynomial (Fin L × Fin 4) ℂ) : MvPolynomial (Fin L) ℂ :=
  eval₂Hom C (fun rc => Fin.cases (X rc.1) (fun k => C (v rc.1 k : ℂ)) rc.2) P

private theorem loopWick_slicePoly_degree {L : ℕ} (v : Fin L → Fin 3 → ℝ)
    (P : MvPolynomial (Fin L × Fin 4) ℂ) :
    (loopWick_slicePoly v P).totalDegree ≤ P.totalDegree := by
  apply totalDegree_eval₂Hom_le_loopWick
  rintro ⟨r, c⟩
  refine Fin.cases ?_ (fun k => ?_) c
  · simp
  · simp

private theorem loopWick_eval_slicePoly {L : ℕ} (v : Fin L → Fin 3 → ℝ)
    (P : MvPolynomial (Fin L × Fin 4) ℂ) (t : Fin L → ℂ) :
    eval t (loopWick_slicePoly v P) =
      eval (fun rc => Fin.cases (t rc.1) (fun k => (v rc.1 k : ℂ)) rc.2) P := by
  rw [loopWick_slicePoly, map_eval₂Hom]
  have h : (eval t).comp C = RingHom.id ℂ := by ext a; simp
  rw [h]
  congr 2
  funext rc
  obtain ⟨r, c⟩ := rc
  refine Fin.cases ?_ (fun k => ?_) c
  · simp
  · simp

private theorem loopWick_eucl_columns {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ)
    (ℓ : Fin L → Fin 4 → ℝ) :
    euclQuad A ℓ = ∑ c : Fin 4, (fun r => ℓ r c) ⬝ᵥ A *ᵥ (fun r => ℓ r c) := by
  simp only [euclQuad, dotProduct, mulVec, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ => by ring

private theorem loopWick_eucl_finCons {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ)
    (t : Fin L → ℝ) (v : Fin L → Fin 3 → ℝ) :
    euclQuad A (fun r => Fin.cons (t r) (v r)) = t ⬝ᵥ A *ᵥ t + quadForm A v := by
  rw [loopWick_eucl_columns, Fin.sum_univ_succ, quadForm_eq_columns_loopWick]
  simp only [Fin.cons_zero, Fin.cons_succ]

private theorem loopWick_mink_finCons {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ)
    (t : Fin L → ℝ) (v : Fin L → Fin 3 → ℝ) :
    minkQuad A (fun r => Fin.cons (t r) (v r)) = -(t ⬝ᵥ A *ᵥ t) + quadForm A v := by
  simp only [minkQuad, QED.Integration.Spatial.quadForm_eq_sum, Fin.cons_zero, Fin.cons_succ,
    mul_add, Finset.sum_add_distrib, dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

private theorem loopWick_slice_eval_real {L : ℕ} (v : Fin L → Fin 3 → ℝ)
    (P : MvPolynomial (Fin L × Fin 4) ℂ) (t : Fin L → ℝ) :
    eval (fun r => (t r : ℂ)) (loopWick_slicePoly v P) =
      eval (fun rc => (((Fin.cons (t rc.1) (v rc.1) : Fin 4 → ℝ) rc.2) : ℂ)) P := by
  rw [loopWick_eval_slicePoly]
  apply congrArg (fun f => eval f P)
  funext rc
  obtain ⟨r, c⟩ := rc
  refine Fin.cases ?_ (fun k => ?_) c
  · rfl
  · rfl

private theorem loopWick_slice_eval_rotated {L : ℕ} (v : Fin L → Fin 3 → ℝ)
    (P : MvPolynomial (Fin L × Fin 4) ℂ) (t : Fin L → ℝ) :
    eval (fun r => I * (t r : ℂ)) (loopWick_slicePoly v P) =
      eval (wickArg (fun r => Fin.cons (t r) (v r))) P := by
  rw [loopWick_eval_slicePoly]
  apply congrArg (fun f => eval f P)
  funext rc
  obtain ⟨r, c⟩ := rc
  refine Fin.cases ?_ (fun k => ?_) c
  · simp [wickArg]
  · simp [wickArg]

private theorem loopWick_inner_wick {L n : ℕ} {A : Matrix (Fin L) (Fin L) ℝ}
    (hA : A.PosDef) {w : ℂ} (hw : w.im < 0) (P : MvPolynomial (Fin L × Fin 4) ℂ)
    (hn : P.totalDegree + L < 2 * n) (v : Fin L → Fin 3 → ℝ) :
    ∫ t : Fin L → ℝ, eval (fun rc => (((Fin.cons (t rc.1) (v rc.1) : Fin 4 → ℝ) rc.2) : ℂ)) P *
      ((((minkQuad A (fun r => Fin.cons (t r) (v r)) : ℝ) : ℂ) + w) ^ n)⁻¹ =
    I ^ L * ∫ t : Fin L → ℝ, eval (wickArg (fun r => Fin.cons (t r) (v r))) P *
      ((((euclQuad A (fun r => Fin.cons (t r) (v r)) : ℝ) : ℂ) + w) ^ n)⁻¹ := by
  have hz : (((quadForm A v : ℝ) : ℂ) + w).im < 0 := by simpa
  have hdeg := loopWick_slicePoly_degree v P
  have h := integral_eval_inv_neg_quadratic_wick_loopWick hA hz (loopWick_slicePoly v P)
    (by omega : (loopWick_slicePoly v P).totalDegree + L < 2 * n)
  simp_rw [loopWick_mink_finCons, loopWick_eucl_finCons, ofReal_add, ofReal_neg, add_assoc,
    ← loopWick_slice_eval_real, ← loopWick_slice_eval_rotated]
  exact h

/-- Absolute integrability of the Euclidean side of polynomial Wick rotation. -/
theorem integrable_wickArg_mul_inv_euclQuad_pow_loopWick {L n : ℕ}
    {A : Matrix (Fin L) (Fin L) ℝ} (hA : A.PosDef) {w : ℂ} (hw : w.im < 0)
    (P : MvPolynomial (Fin L × Fin 4) ℂ) (hn : P.totalDegree + 4 * L < 2 * n) :
    Integrable (fun ℓ : Fin L → Fin 4 → ℝ =>
      eval (wickArg ℓ) P * ((((euclQuad A ℓ : ℝ) : ℂ) + w) ^ n)⁻¹) := by
  let e := MeasurableEquiv.curry (Fin L) (Fin 4) ℝ
  have he : MeasurePreserving e volume volume := measurePreserving_loopWick_curry L 4
  let B := blockDiagonal (fun _ : Fin 4 => A)
  have hB : B.PosDef := posDef_blockDiagonal_loopWick hA
  have hq (x : Fin L × Fin 4 → ℝ) : euclQuad A (e x) = x ⬝ᵥ B *ᵥ x := by
    rw [loopWick_eucl_columns, dotProduct_blockDiagonal_loopWick]
    rfl
  have hs : ((P.totalDegree : ℝ) + Fintype.card (Fin L × Fin 4)) / 2 < (n : ℂ).re := by
    have hc : (P.totalDegree : ℝ) + 4 * L < 2 * (n : ℝ) := by exact_mod_cast hn
    simp [Fintype.card_prod]
    linarith
  have hw' : w ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr hw.ne)
  let f (x : Fin L × Fin 4 → ℝ) : ℂ := eval (wickArg (e x)) P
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
  exact integrable_growth_mul_quadratic_cpow_loopWick hB hw' hs hcont
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (fun x => norm_eval_le_loopWick P (le_max_left _ _) (hnorm x))

private noncomputable def loopWick_splitEquiv (L : ℕ) :
    (Fin L → Fin 4 → ℝ) ≃ᵐ ((Fin L → ℝ) × (Fin L → Fin 3 → ℝ)) :=
  (MeasurableEquiv.piCongrRight (fun _ : Fin L =>
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0)).trans
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ (Fin 3 → ℝ) (Fin L))

private theorem loopWick_split_measurePreserving (L : ℕ) :
    MeasurePreserving (loopWick_splitEquiv L) volume (volume.prod volume) := by
  have h₁ := volume_preserving_pi (ι := Fin L) (fun _ =>
    volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0)
  have h₂ := volume_measurePreserving_arrowProdEquivProdArrow ℝ (Fin 3 → ℝ) (Fin L)
  exact h₂.comp h₁

private theorem loopWick_split_symm (L : ℕ) (p : (Fin L → ℝ) × (Fin L → Fin 3 → ℝ)) :
    (loopWick_splitEquiv L).symm p = fun r => Fin.cons (p.1 r) (p.2 r) := by
  apply (loopWick_splitEquiv L).injective
  rw [MeasurableEquiv.apply_symm_apply]
  apply Prod.ext
  · funext i
    rfl
  · funext i j
    rfl

private theorem integrable_loopWick_eucl_pair {L n : ℕ}
    {A : Matrix (Fin L) (Fin L) ℝ} (hA : A.PosDef) {w : ℂ} (hw : w.im < 0)
    (P : MvPolynomial (Fin L × Fin 4) ℂ) (hn : P.totalDegree + 4 * L < 2 * n) :
    Integrable (fun p : (Fin L → ℝ) × (Fin L → Fin 3 → ℝ) =>
      eval (wickArg (fun r => Fin.cons (p.1 r) (p.2 r))) P *
        ((((euclQuad A (fun r => Fin.cons (p.1 r) (p.2 r)) : ℝ) : ℂ) + w) ^ n)⁻¹)
      (volume.prod volume) := by
  let e := loopWick_splitEquiv L
  have he := (loopWick_split_measurePreserving L).symm e
  have hf := integrable_wickArg_mul_inv_euclQuad_pow_loopWick hA hw P hn
  have hg := (he.integrable_comp_emb e.symm.measurableEmbedding).2 hf
  simpa only [e, Function.comp_def, loopWick_split_symm] using hg

/-- P1.6 Wick rotation with a polynomial numerator. -/
theorem jointEnergyFirstIntegral_eval_mul_inv_minkQuad_pow {L : ℕ}
    {A : Matrix (Fin L) (Fin L) ℝ} (hA : A.PosDef) {w : ℂ} (hw : w.im < 0) {n : ℕ}
    (P : MvPolynomial (Fin L × Fin 4) ℂ) (hn : P.totalDegree + 4 * L < 2 * n) :
    QED.TwoLoop.jointEnergyFirstIntegral L (fun ℓ =>
        MvPolynomial.eval (fun sμ => (ℓ sμ.1 sμ.2 : ℂ)) P *
          ((((minkQuad A ℓ : ℝ) : ℂ) + w) ^ n)⁻¹) =
      I ^ L * ∫ ℓE : Fin L → Fin 4 → ℝ,
        MvPolynomial.eval (wickArg ℓE) P * ((((euclQuad A ℓE : ℝ) : ℂ) + w) ^ n)⁻¹ := by
  rw [QED.TwoLoop.jointEnergyFirstIntegral]
  simp_rw [loopWick_inner_wick hA hw P (by omega : P.totalDegree + L < 2 * n)]
  rw [integral_const_mul]
  let e := loopWick_splitEquiv L
  have he := (loopWick_split_measurePreserving L).symm e
  have hf := integrable_loopWick_eucl_pair hA hw P hn
  rw [← (integral_prod_symm _ hf)]
  congr 1
  simpa only [e, Function.comp_def, loopWick_split_symm] using
    he.integral_comp' (fun ℓE : Fin L → Fin 4 → ℝ =>
      eval (wickArg ℓE) P * ((((euclQuad A ℓE : ℝ) : ℂ) + w) ^ n)⁻¹)

/-- For every fixed spatial momentum the Minkowski energy integral converges
absolutely. The complex value of that energy integral is integrable over the spatial momenta. -/
theorem integrable_energyFirst_eval_mul_inv_minkQuad_pow_loopWick {L n : ℕ}
    {A : Matrix (Fin L) (Fin L) ℝ} (hA : A.PosDef) {w : ℂ} (hw : w.im < 0)
    (P : MvPolynomial (Fin L × Fin 4) ℂ) (hn : P.totalDegree + 4 * L < 2 * n) :
    (∀ v : Fin L → Fin 3 → ℝ, Integrable (fun t : Fin L → ℝ =>
      eval (fun rc => ((Fin.cons (t rc.1) (v rc.1) : Fin 4 → ℝ) rc.2 : ℂ)) P *
        ((((minkQuad A (fun r => Fin.cons (t r) (v r)) : ℝ) : ℂ) + w) ^ n)⁻¹)) ∧
    Integrable (fun v : Fin L → Fin 3 → ℝ => ∫ t : Fin L → ℝ,
      eval (fun rc => ((Fin.cons (t rc.1) (v rc.1) : Fin 4 → ℝ) rc.2 : ℂ)) P *
        ((((minkQuad A (fun r => Fin.cons (t r) (v r)) : ℝ) : ℂ) + w) ^ n)⁻¹) := by
  constructor
  · intro v
    have hz : (((quadForm A v : ℝ) : ℂ) + w).im < 0 := by simpa
    have hdeg := loopWick_slicePoly_degree v P
    simp_rw [loopWick_mink_finCons, ofReal_add, ofReal_neg, add_assoc,
      ← loopWick_slice_eval_real]
    exact integrable_eval_mul_inv_neg_quadratic_loopWick hA hz _ (by omega)
  · have hf := (integrable_loopWick_eucl_pair hA hw P hn).integral_prod_right
    have hscaled := hf.const_mul (I ^ L)
    refine hscaled.congr (Filter.Eventually.of_forall fun v => ?_)
    exact (loopWick_inner_wick hA hw P (by omega) v).symm

/-- Both integrations of the constant-numerator Minkowski expression converge in energy-first
order, by the polynomial convergence theorem at the constant polynomial one. -/
theorem integrable_energyFirst_inv_minkQuad_pow_loopWick {L n : ℕ}
    {A : Matrix (Fin L) (Fin L) ℝ} (hA : A.PosDef) {w : ℂ} (hw : w.im < 0)
    (hn : 4 * L < 2 * n) :
    (∀ v : Fin L → Fin 3 → ℝ, Integrable (fun t : Fin L → ℝ =>
      ((((minkQuad A (fun r => Fin.cons (t r) (v r)) : ℝ) : ℂ) + w) ^ n)⁻¹)) ∧
    Integrable (fun v : Fin L → Fin 3 → ℝ => ∫ t : Fin L → ℝ,
      ((((minkQuad A (fun r => Fin.cons (t r) (v r)) : ℝ) : ℂ) + w) ^ n)⁻¹) := by
  simpa using integrable_energyFirst_eval_mul_inv_minkQuad_pow_loopWick hA hw 1 (by simpa using hn)

end QED.Integration.LoopWick
