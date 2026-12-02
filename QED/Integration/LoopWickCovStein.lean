/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.LoopWickCovAlgebra
public import QED.Integration.LoopWickRot
import QED.Integration.LoopWickJoint
import QED.Integration.LoopWickStein

/-! Stein recursion for the Wick-rotated polynomial functional. -/

public section

open Complex Matrix MeasureTheory MvPolynomial

namespace QED.Integration.LoopWick

/-- The Wick-rotated numerator integral at a given denominator power. -/
@[expose] noncomputable def wickIntegral {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ)
    (w : ℂ) (n : ℕ) (P : MvPolynomial (Fin L × Fin 4) ℂ) : ℂ :=
  ∫ ℓE : Fin L → Fin 4 → ℝ, eval (wickArg ℓE) P *
    ((((euclQuad A ℓE : ℝ) : ℂ) + w) ^ n)⁻¹

/-- Scalar multiplication commutes with the Wick-rotated functional. -/
theorem wickIntegral_C_mul {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ) (w : ℂ) (n : ℕ)
    (c : ℂ) (P : MvPolynomial (Fin L × Fin 4) ℂ) :
    wickIntegral A w n (C c * P) = c * wickIntegral A w n P := by
  simp only [wickIntegral, map_mul, eval_C, mul_assoc, integral_const_mul]

/-- Finite sums commute with the Wick-rotated functional on its convergent degree range. -/
theorem wickIntegral_finsetSum {κ : Type*} {L n : ℕ} {A : Matrix (Fin L) (Fin L) ℝ}
    (hA : A.PosDef) {w : ℂ} (hw : w.im < 0) (s : Finset κ)
    (P : κ → MvPolynomial (Fin L × Fin 4) ℂ)
    (hn : ∀ j ∈ s, (P j).totalDegree + 4 * L < 2 * n) :
    wickIntegral A w n (∑ j ∈ s, P j) = ∑ j ∈ s, wickIntegral A w n (P j) := by
  simp only [wickIntegral, map_sum, Finset.sum_mul]
  exact integral_finsetSum s fun i hi =>
    integrable_wickArg_mul_inv_euclQuad_pow_loopWick hA hw (P i) (hn i hi)

/-- The column of the inverse loop matrix tensored with the mostly-plus metric. -/
@[expose] noncomputable def wickCovContraction {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ)
    (i j : Fin L × Fin 4) : ℂ :=
  ((A⁻¹ j.1 i.1 * Minkowski.metric j.2 i.2 : ℝ) : ℂ)

private noncomputable def wickPhase (μ : Fin 4) : ℂ := if μ = 0 then I else 1

private noncomputable def wickPhaseSubst (L : ℕ) :
    MvPolynomial (Fin L × Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin L × Fin 4) ℂ :=
  aeval fun i => C (wickPhase i.2) * X i

private theorem wickPhaseSubst_degree {L : ℕ} (P : MvPolynomial (Fin L × Fin 4) ℂ) :
    (wickPhaseSubst L P).totalDegree ≤ P.totalDegree := by
  apply totalDegree_eval₂Hom_le_loopWick
  intro i
  exact (totalDegree_mul _ _).trans (by simp)

private theorem curry_euclQuad {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ)
    (x : Fin L × Fin 4 → ℝ) :
    euclQuad A (MeasurableEquiv.curry (Fin L) (Fin 4) ℝ x) =
      x ⬝ᵥ blockDiagonal (fun _ : Fin 4 => A) *ᵥ x := by
  rw [dotProduct_blockDiagonal_loopWick]
  simp only [euclQuad, dotProduct, mulVec, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun μ _ => by
    change A s t * (x (s, μ) * x (t, μ)) = x (s, μ) * (A s t * x (t, μ))
    ring

private theorem eval_wickPhaseSubst {L : ℕ} (x : Fin L × Fin 4 → ℝ)
    (P : MvPolynomial (Fin L × Fin 4) ℂ) :
    eval (fun i => (x i : ℂ)) (wickPhaseSubst L P) =
      eval (wickArg (MeasurableEquiv.curry (Fin L) (Fin 4) ℝ x)) P := by
  change eval (fun i => (x i : ℂ)) (eval₂ C (fun i => C (wickPhase i.2) * X i) P) = _
  rw [eval₂_comp_left (eval (fun i => (x i : ℂ)))]
  have h : (eval fun i => (x i : ℂ)).comp C = RingHom.id ℂ := by ext a; simp
  rw [h]
  congr 1
  funext ⟨s, μ⟩
  by_cases hμ : μ = 0
  · subst μ
    simp [wickPhase, wickArg, Function.comp_apply, MeasurableEquiv.curry]
  · simp [wickPhase, wickArg, hμ, Function.comp_apply, MeasurableEquiv.curry]

private theorem wickIntegral_flat {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ) (w : ℂ) (n : ℕ)
    (P : MvPolynomial (Fin L × Fin 4) ℂ) :
    wickIntegral A w n P =
      ∫ x : Fin L × Fin 4 → ℝ, eval (fun i => (x i : ℂ)) (wickPhaseSubst L P) *
        (((x ⬝ᵥ blockDiagonal (fun _ : Fin 4 => A) *ᵥ x : ℝ) : ℂ) + w) ^ (-(n : ℂ)) := by
  rw [wickIntegral, ← (measurePreserving_loopWick_curry L 4).integral_comp']
  simp only [eval_wickPhaseSubst, curry_euclQuad, cpow_neg, cpow_natCast]

private theorem wickCov_block_inverse {L : ℕ} {A : Matrix (Fin L) (Fin L) ℝ}
    (hA : A.PosDef) :
    (blockDiagonal fun _ : Fin 4 => A)⁻¹ = blockDiagonal (fun _ : Fin 4 => A⁻¹) := by
  apply inv_eq_right_inv
  rw [← blockDiagonal_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne')]
  exact blockDiagonal_one

private theorem wickPhase_mul_block_inverse {L : ℕ} {A : Matrix (Fin L) (Fin L) ℝ}
    (hA : A.PosDef) (i j : Fin L × Fin 4) :
    wickPhase j.2 * (wickPhase i.2 * ((blockDiagonal (fun _ : Fin 4 => A))⁻¹ j i : ℂ)) =
      wickCovContraction A i j := by
  rw [wickCov_block_inverse hA, blockDiagonal_apply]
  by_cases h : j.2 = i.2
  · by_cases hi : i.2 = 0
    · simp [wickCovContraction, Minkowski.metric, wickPhase, h, hi, ← mul_assoc, I_mul_I]
    · simp [wickCovContraction, Minkowski.metric, wickPhase, h, hi]
  · simp [wickCovContraction, Minkowski.metric, h]

private theorem wickPhaseSubst_contraction {L : ℕ} {A : Matrix (Fin L) (Fin L) ℝ}
    (hA : A.PosDef) (i : Fin L × Fin 4) (P : MvPolynomial (Fin L × Fin 4) ℂ) :
    wickCovDeriv (fun j => wickPhase i.2 *
        ((blockDiagonal (fun _ : Fin 4 => A))⁻¹ j i : ℂ)) (wickPhaseSubst L P) =
      wickPhaseSubst L (wickCovDeriv (wickCovContraction A i) P) := by
  apply wickCovDeriv_aeval
  intro j
  have h := wickCovDeriv_sum_C_mul_X
    (fun j => wickPhase i.2 * ((blockDiagonal (fun _ : Fin 4 => A))⁻¹ j i : ℂ))
    (fun _ : Unit => wickPhase j.2) (fun _ => j)
  simpa only [Finset.univ_unique, Finset.sum_singleton, wickPhase_mul_block_inverse hA] using h

/-- Wick-rotated Stein recursion for multiplying a polynomial by one loop coordinate. -/
theorem wickIntegral_mul_X {L n : ℕ} {A : Matrix (Fin L) (Fin L) ℝ}
    (hA : A.PosDef) {w : ℂ} (hw : w.im < 0)
    (P : MvPolynomial (Fin L × Fin 4) ℂ) (i : Fin L × Fin 4)
    (hn : P.totalDegree + 4 * L + 1 < 2 * n) :
    wickIntegral A w n (P * X i) = (1 / (2 * ((n : ℂ) - 1))) *
      wickIntegral A w (n - 1) (wickCovDeriv (wickCovContraction A i) P) := by
  let B := blockDiagonal (fun _ : Fin 4 => A)
  let c : Fin L × Fin 4 → ℝ := Pi.single i 1
  let v : Fin L × Fin 4 → ℂ := fun j => (B⁻¹ j i : ℂ)
  have hc : ∀ x : Fin L × Fin 4 → ℝ, c ⬝ᵥ x = x i := by
    intro x
    simp [c, single_dotProduct]
  have hv : ∀ j, ((blockDiagonal (fun _ : Fin 4 => A))⁻¹ *ᵥ c) j =
      (blockDiagonal (fun _ : Fin 4 => A))⁻¹ j i := by
    intro j
    exact congrFun (mulVec_single_one _ i) j
  have hs : ((wickPhaseSubst L P).totalDegree : ℝ) + Fintype.card (Fin L × Fin 4) + 1 <
      2 * (n : ℂ).re := by
    have hdeg := wickPhaseSubst_degree P
    have h : (wickPhaseSubst L P).totalDegree + L * 4 + 1 < 2 * n := by omega
    simp only [Fintype.card_prod, Fintype.card_fin, natCast_re]
    exact_mod_cast h
  have hw' : w ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr hw.ne)
  have h := integral_dot_mul_eval_quadratic_cpow_loopWick
    (posDef_blockDiagonal_loopWick (K := 4) hA) hw' (wickPhaseSubst L P) hs c
  simp only [hc, hv, smul_eq_C_mul] at h
  change (∫ x : Fin L × Fin 4 → ℝ, (x i : ℂ) * eval (fun j => (x j : ℂ))
      (wickPhaseSubst L P) * (((x ⬝ᵥ B *ᵥ x : ℝ) : ℂ) + w) ^ (-(n : ℂ))) =
    (1 / (2 * ((n : ℂ) - 1))) * ∫ x : Fin L × Fin 4 → ℝ,
      eval (fun j => (x j : ℂ)) (wickCovDeriv v (wickPhaseSubst L P)) *
        (((x ⬝ᵥ B *ᵥ x : ℝ) : ℂ) + w) ^ (-((n : ℂ) - 1)) at h
  have hcast : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 :=
    by rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  rw [wickIntegral_flat, wickIntegral_flat, hcast, ← wickPhaseSubst_contraction hA,
    show (fun j => wickPhase i.2 *
      ((blockDiagonal (fun _ : Fin 4 => A))⁻¹ j i : ℂ)) = wickPhase i.2 • v from rfl,
    wickCovDeriv_smul_dir]
  have hX : wickPhaseSubst L (X i) = C (wickPhase i.2) * X i := aeval_X _ _
  simp only [map_mul, hX, eval_C, eval_X, mul_assoc, integral_const_mul]
  have hleft : (∫ x : Fin L × Fin 4 → ℝ, eval (fun j => (x j : ℂ)) (wickPhaseSubst L P) *
      (wickPhase i.2 * ((x i : ℂ) * (((x ⬝ᵥ B *ᵥ x : ℝ) : ℂ) + w) ^ (-(n : ℂ))))) =
      wickPhase i.2 * ∫ x : Fin L × Fin 4 → ℝ,
        (x i : ℂ) * eval (fun j => (x j : ℂ)) (wickPhaseSubst L P) *
          (((x ⬝ᵥ B *ᵥ x : ℝ) : ℂ) + w) ^ (-(n : ℂ)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    ring
  rw [hleft, h]
  ring

end QED.Integration.LoopWick
