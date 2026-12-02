/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.LoopParamNumerator
import QED.Integration.LoopWickGrowth
import QED.Integration.LoopWickSubstitution
import Mathlib.Algebra.MvPolynomial.CommRing

/-! # Products of polynomials in the routed line momenta -/

public section

open Complex MvPolynomial
open QED.Integration.LoopParam QED.Integration.LoopWick

namespace QED.ChainProof.SetDWard

/-- An affine line coordinate written as a polynomial of the loop coordinates. -/
@[expose] noncomputable def sdLinePoly {L n : ℕ} (a : Fin n → Fin L → ℝ)
    (p : Fin n → Fin 4 → ℝ) (i : Fin n) (μ : Fin 4) : MvPolynomial (Fin L × Fin 4) ℂ :=
  ∑ s, C (a i s : ℂ) * X (s, μ) + C (p i μ : ℂ)

/-- A polynomial line factor for each line, multiplied by a spinor coefficient. -/
@[expose] noncomputable def sdProductPoly {L n : ℕ} (a : Fin n → Fin L → ℝ)
    (p : Fin n → Fin 4 → ℝ) (P : Fin n → MvPolynomial (Fin 4) ℂ) (C₀ : ℂ) :
    MvPolynomial (Fin L × Fin 4) ℂ :=
  C C₀ * ∏ i, eval₂Hom C (sdLinePoly a p i) (P i)

private theorem sd_linePoly_degree {L n : ℕ} (a : Fin n → Fin L → ℝ)
    (p : Fin n → Fin 4 → ℝ) (i : Fin n) (μ : Fin 4) :
    (sdLinePoly a p i μ).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
  refine totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans ?_
  simp

/-- The factorwise degree survives the affine routing substitution. -/
theorem sd_productPoly_degree_le {L n : ℕ} (a : Fin n → Fin L → ℝ)
    (p : Fin n → Fin 4 → ℝ) (P : Fin n → MvPolynomial (Fin 4) ℂ) (C₀ : ℂ)
    (d : Fin n → ℕ) (hd : ∀ i, (P i).totalDegree ≤ d i) :
    (sdProductPoly a p P C₀).totalDegree ≤ ∑ i, d i := by
  unfold sdProductPoly
  refine (totalDegree_mul _ _).trans ?_
  simp only [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (totalDegree_eval₂Hom_le_loopWick _ _ (sd_linePoly_degree a p i)).trans (hd i)

/-- The affine momenta evaluated on a complex tuple of loop coordinates. -/
@[expose] noncomputable def sdComplexLine {L n : ℕ} (a : Fin n → Fin L → ℝ)
    (p : Fin n → Fin 4 → ℝ) (z : Fin L × Fin 4 → ℂ) (i : Fin n) (μ : Fin 4) : ℂ :=
  ∑ s, (a i s : ℂ) * z (s, μ) + (p i μ : ℂ)

theorem sd_productPoly_eval {L n : ℕ} (a : Fin n → Fin L → ℝ)
    (p : Fin n → Fin 4 → ℝ) (P : Fin n → MvPolynomial (Fin 4) ℂ) (C₀ : ℂ)
    (z : Fin L × Fin 4 → ℂ) :
    eval z (sdProductPoly a p P C₀) = C₀ * ∏ i, eval (sdComplexLine a p z i) (P i) := by
  simp only [sdProductPoly, map_mul, eval_C, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_eval₂Hom]
  have hC : (eval z).comp C = RingHom.id ℂ := by ext a; simp
  rw [hC]
  congr 2
  funext μ
  simp [sdLinePoly, sdComplexLine]

theorem sd_productPoly_eval_real {L n : ℕ} (a : Fin (n + 1) → Fin L → ℝ)
    (p : Fin (n + 1) → Fin 4 → ℝ) (P : Fin (n + 1) → MvPolynomial (Fin 4) ℂ)
    (C₀ : ℂ) (ℓ : Fin L → Fin 4 → ℝ) :
    loopParamEval (sdProductPoly a p P C₀) ℓ =
      C₀ * ∏ i, eval (fun μ => (lineMomentum a p i ℓ μ : ℂ)) (P i) := by
  rw [loopParamEval, sd_productPoly_eval]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  apply congrArg (fun z => eval z (P i))
  funext μ
  simp [sdComplexLine, lineMomentum]

/-- A bound for the product retaining the separate growth degree of each line. -/
theorem sd_productPoly_eval_bound {L n : ℕ} (a : Fin n → Fin L → ℝ)
    (p : Fin n → Fin 4 → ℝ) (P : Fin n → MvPolynomial (Fin 4) ℂ) (C₀ : ℂ)
    (z : Fin L × Fin 4 → ℂ) (d : Fin n → ℕ) (hd : ∀ i, (P i).totalDegree ≤ d i)
    (C₁ : ℝ) (hC₁ : 1 ≤ C₁) (R : Fin n → ℝ) (hR : ∀ i, 1 ≤ R i)
    (hz : ∀ i μ, ‖sdComplexLine a p z i μ‖ ≤ C₁ * R i) :
    ‖eval z (sdProductPoly a p P C₀)‖ ≤
      (‖C₀‖ * ∏ i, (∑ e ∈ (P i).support, ‖(P i).coeff e‖) * C₁ ^ d i) *
        ∏ i, R i ^ d i := by
  classical
  rw [sd_productPoly_eval, norm_mul, norm_prod, mul_assoc, ← Finset.prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  have h : 1 ≤ C₁ * R i := one_le_mul_of_one_le_of_one_le hC₁ (hR i)
  have he := norm_eval_le_loopWick (P i) h (hz i)
  rw [mul_assoc, ← mul_pow]
  exact he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (hd i))
    (Finset.sum_nonneg fun _ _ => norm_nonneg _))

end QED.ChainProof.SetDWard

end
