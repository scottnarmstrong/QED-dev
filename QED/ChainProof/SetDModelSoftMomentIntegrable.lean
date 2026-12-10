/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelSoftMoment
import QED.ChainProof.SetDModelGaussianBound
import QED.Integration.LoopWickSpatial

/-!
# Absolute integrability and reflection of centered Gaussian moments

Evaluation at a routed, shifted Wick argument is polynomial in the
flat real loop variables. A positive definite reference form controls
that polynomial and permits centered reflection.
-/

public section

open Complex Matrix MeasureTheory MvPolynomial
open QED.ChainProof.SetDWard QED.ChainProof.SetDWordTrace
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.DimReg (posOrthant)

namespace QED.ChainProof.SetDModel

private theorem euclQuad_eq_block (A : Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin 3 × Fin 4 → ℝ) :
    euclQuad A ((MeasurableEquiv.curry (Fin 3) (Fin 4) ℝ) x) =
      x ⬝ᵥ blockDiagonal (fun _ : Fin 4 => A) *ᵥ x := by
  rw [dotProduct_blockDiagonal_loopWick]
  simp only [euclQuad, dotProduct, mulVec, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ => by
    change A r t * (x (r, c) * x (t, c)) = x (r, c) * (A r t * x (t, c))
    ring

private theorem routeComplex_as_matrix (o : Bool) (x : Fin 3 × Fin 4 → ℂ) (j : Fin 3 × Fin 4) :
    sdModelRouteComplex o x j = ∑ s, (sdWordTraceRouteMatrix o j.1 s : ℂ) * x (s, j.2) := by
  obtain ⟨r, c⟩ := j
  cases o <;> fin_cases r <;>
    simp [sdModelRouteComplex, sdWordTraceRouteMatrix, Fin.sum_univ_three]
  ring

/-- Each soft centered, routed polynomial insertion is absolutely integrable
at every positive parameter. -/
theorem sdModel_integrable_softCenteredGaussian
    (o : Bool) {z : Fin 8 → ℝ} (hz : z ∈ posOrthant 8)
    (P : MvPolynomial (Fin 3 × Fin 4) ℂ) :
    Integrable (fun ℓ => eval (sdModelRouteComplex o (sdModelSoftWickArg o z ℓ)) P *
      exp (-(euclQuad (symanzikMatrix (sdSoftAlpha o) z) ℓ +
        symanzikV (sdSoftAlpha o) (sdSoftOffset 1) (sdSoftMass 1 1) z : ℝ))) := by
  let e := MeasurableEquiv.curry (Fin 3) (Fin 4) ℝ
  have he : MeasurePreserving e volume volume := measurePreserving_loopWick_curry 3 4
  let A := symanzikMatrix (sdSoftAlpha o) z
  let B := blockDiagonal (fun _ : Fin 4 => A)
  let v := symanzikV (sdSoftAlpha o) (sdSoftOffset 1) (sdSoftMass 1 1) z
  let s := loopMomenta (energyShift (sdSoftAlpha o) (sdSoftOffset 1) z)
    (spatialShift (sdSoftAlpha o) (sdSoftOffset 1) z)
  let W (j : Fin 3 × Fin 4) : MvPolynomial (Fin 3 × Fin 4) ℂ :=
    (if j.2 = 0 then C I * X j else X j) - C (s j.1 j.2 : ℂ)
  let X' (j : Fin 3 × Fin 4) : MvPolynomial (Fin 3 × Fin 4) ℂ :=
    ∑ r, C (sdWordTraceRouteMatrix o j.1 r : ℂ) * W (r, j.2)
  let P' := eval₂Hom C X' P
  have heP (x : Fin 3 × Fin 4 → ℝ) :
      eval (fun j => (x j : ℂ)) P' =
        eval (sdModelRouteComplex o (sdModelSoftWickArg o z (e x))) P := by
    rw [show P' = eval₂Hom C X' P from rfl, map_eval₂Hom]
    simp only [coe_eval₂Hom, eval]
    congr 1
    · ext c
      exact eval₂_C _ _ _
    · funext j
      rw [routeComplex_as_matrix]
      simp only [X', eval₂_sum, eval₂_mul, eval₂_C, RingHom.id_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases h : j.2 = 0 <;>
        simp [W, h, sdModelSoftWickArg, sdModelShiftedWickArg, wickArg, s, e,
          MeasurableEquiv.curry]
  let q (x : Fin 3 × Fin 4 → ℝ) : ℂ := (x ⬝ᵥ B *ᵥ x + v : ℝ)
  let p (x : Fin 3 × Fin 4 → ℝ) := eval (fun j => (x j : ℂ)) P'
  have hp : Continuous p := by
    simp only [p, eval_eq]
    fun_prop
  have hq : Continuous q := by
    simp only [q, dotProduct, mulVec]
    fun_prop
  have h₀ : Integrable (fun x => p x * exp (-q x)) :=
    sdModel_integrable_mul_gaussian_of_growth
      (posDef_blockDiagonal_loopWick (sdModel_softMatrix_posDef o hz)) P'.totalDegree
      (by positivity) (-v) hp.measurable hq.measurable
      (fun x => norm_eval_le_loopWick P' (le_max_left _ _)
        (fun j => by simpa only [norm_real] using
          (norm_le_pi_norm x j).trans (le_max_right 1 _)))
      (fun x => by simp only [q, B, A, ofReal_re, sub_neg_eq_add, le_refl])
  apply (he.integrable_comp_emb e.measurableEmbedding).mp
  refine h₀.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [p, heP, q, Function.comp_apply, euclQuad_eq_block, A, B, v, e]

/-- Reflection averaging does not change the integral of a routed polynomial
against the centered soft Gaussian. -/
theorem sdModel_integral_softCenteredGaussian_even
    (o : Bool) {z : Fin 8 → ℝ} (hz : z ∈ posOrthant 8)
    (P : MvPolynomial (Fin 3 × Fin 4) ℂ) :
    let N := fun ℓ => eval (sdModelRouteComplex o (sdModelSoftWickArg o z ℓ)) P
    let V := symanzikV (sdSoftAlpha o) (sdSoftOffset 1) (sdSoftMass 1 1) z
    let A := symanzikMatrix (sdSoftAlpha o) z
    (∫ ℓ, ((N ℓ + N (-ℓ)) / 2) * exp (-(euclQuad A ℓ + V : ℝ))) =
      ∫ ℓ, N ℓ * exp (-(euclQuad A ℓ + V : ℝ)) := by
  intro N V A
  let f (ℓ : Fin 3 → Fin 4 → ℝ) := N ℓ * exp (-(euclQuad A ℓ + V : ℝ))
  have hi : Integrable f := sdModel_integrable_softCenteredGaussian o hz P
  let neg := MeasurableEquiv.neg (Fin 3 → Fin 4 → ℝ)
  have he : MeasurePreserving neg volume volume := Measure.measurePreserving_neg volume
  have hn : Integrable (fun ℓ => f (-ℓ)) := (he.integrable_comp_emb neg.measurableEmbedding).mpr hi
  have hN : (∫ ℓ, f (-ℓ)) = ∫ ℓ, f ℓ := he.integral_comp' f
  have hquad (ℓ : Fin 3 → Fin 4 → ℝ) : euclQuad A (-ℓ) = euclQuad A ℓ := by
    simp only [euclQuad, Pi.neg_apply, neg_mul_neg]
  have hφ (ℓ : Fin 3 → Fin 4 → ℝ) :
      ((N ℓ + N (-ℓ)) / 2) * exp (-(euclQuad A ℓ + V : ℝ)) = (f ℓ + f (-ℓ)) / 2 := by
    simp only [f, hquad]
    ring
  simp_rw [hφ]
  rw [integral_div, integral_add hi hn, hN, ← two_mul, mul_div_cancel_left₀]
  exact two_ne_zero

end QED.ChainProof.SetDModel
