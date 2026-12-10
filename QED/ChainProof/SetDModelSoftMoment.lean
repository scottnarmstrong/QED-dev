/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelSoftSquare
public import QED.ChainProof.SetDModelFamilyGaussianDeriv

/-!
# Canonical moments evaluated on the soft centered contour

The soft energy shift has no spatial components. Its routed contour is
reached by an imaginary translation before the unit-determinant change
of loop variables.
-/

public section

open Complex Matrix MeasureTheory MvPolynomial
open QED.ChainProof.SetDWard QED.ChainProof.SetDWordTrace
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.DimReg (posOrthant mem_posOrthant)

namespace QED.ChainProof.SetDModel

/-- The soft Gram matrix is positive definite at every positive parameter. -/
theorem sdModel_softMatrix_posDef (o : Bool) {z : Fin 8 → ℝ} (hz : z ∈ posOrthant 8) :
    (symanzikMatrix (sdSoftAlpha o) z).PosDef := by
  apply posDef_symanzikMatrix _ (mem_posOrthant.mp hz)
  intro y h
  have h₀ : y 0 = 0 := by
    simpa [sdSoftAlpha, sdSoftRows, Fin.sum_univ_three] using h 0
  have h₁ : y 1 = 0 := by
    simpa [sdSoftAlpha, sdSoftRows, Fin.sum_univ_three] using h 1
  have h₂ : y 2 = 0 := by
    simpa [sdSoftAlpha, sdSoftRows, Fin.sum_univ_three] using h 5
  funext k
  fin_cases k <;> assumption

private theorem route_shift_spatial_zero (o : Bool) (t : Fin 3 → ℝ) (s c : Fin 3) :
    sdWordTraceRouteReal o (loopMomenta t 0) s c.succ = 0 := by
  rw [sdWordTrace_route_apply]
  simp [loopMomenta]

/-- Canonical fixed-contour moments agree with the centered soft integral in
the original model variables. -/
theorem sdModel_familyGaussianMoment_eq_softCentered
    (o : Bool) {z : Fin 8 → ℝ} (hz : z ∈ posOrthant 8)
    (P : MvPolynomial (Fin 3 × Fin 4) ℂ) :
    sdModelFamilyGaussianMoment P (sdModelFamilyFaceParam o z) =
      ∫ ℓ, eval (sdModelRouteComplex o (sdModelSoftWickArg o z ℓ)) P *
        exp (-(euclQuad (symanzikMatrix (sdSoftAlpha o) z) ℓ +
          symanzikV (sdSoftAlpha o) (sdSoftOffset 1) (sdSoftMass 1 1) z : ℝ)) := by
  let Z := sdModelFamilyFaceParam o z
  let t := energyShift (sdSoftAlpha o) (sdSoftOffset 1) z
  let S := sdWordTraceRouteReal o (loopMomenta t 0)
  let b (j : Fin 3 × Fin 4) := S j.1 j.2
  let e := MeasurableEquiv.curry (Fin 3) (Fin 4) ℝ
  let X (ℓ : Fin 3 → Fin 4 → ℝ) (j : Fin 3 × Fin 4) := (ℓ j.1 j.2 : ℂ) + I * (b j : ℂ)
  let F (ℓ : Fin 3 → Fin 4 → ℝ) := eval (sdModelWickLinear (X ℓ)) P *
    exp (-sdModelFamilyComplexExponent Z (X ℓ))
  have he : MeasurePreserving e volume volume := measurePreserving_loopWick_curry 3 4
  have harg (ℓ : Fin 3 → Fin 4 → ℝ) :
      sdModelWickLinear (X (sdWordTraceRouteReal o ℓ)) =
        sdModelRouteComplex o (sdModelSoftWickArg o z ℓ) := by
    unfold sdModelSoftWickArg sdModelShiftedWickArg
    rw [sdModel_softSpatialShift_zero, sdModel_routeComplex_wick_sub]
    funext j
    obtain ⟨s, c⟩ := j
    induction c using Fin.cases with
    | zero =>
      simp only [sdModelWickLinear, X, wickArg, b, S, ite_true, mul_add, ← mul_assoc, I_mul_I,
        neg_one_mul, sub_eq_add_neg, t]
    | succ c =>
      simp [sdModelWickLinear, X, wickArg, b, S, Fin.succ_ne_zero, route_shift_spatial_zero]
  obtain ⟨hZ, hA⟩ := sdModel_familyGaussianDomain_pos (sdModel_familyFaceParam_mem o hz)
  have hdet := (sdModel_softMatrix_posDef o hz).det_pos.ne'
  have hsum := (Finset.sum_pos (fun i _ => mem_posOrthant.mp hz i) Finset.univ_nonempty).ne'
  calc
    _ = ∫ x : Fin 3 × Fin 4 → ℝ, F (e x) :=
      sdModel_integral_familyGaussian_eq_contourShift Z hZ.ne' hA P b
    _ = ∫ ℓ, F ℓ := he.integral_comp' F
    _ = ∫ ℓ, F (sdWordTraceRouteReal o ℓ) := (sdModel_integral_routeReal o F).symm
    _ = _ := by
      apply integral_congr_ae (Filter.Eventually.of_forall fun ℓ => ?_)
      change eval (sdModelWickLinear (X (sdWordTraceRouteReal o ℓ))) P * exp (-_ ) = _
      rw [harg, ← sdModel_routedSoftQuadratic_wick o z hsum hdet ℓ]
      simp only [sdModelFamilyComplexExponent, harg, Z]

end QED.ChainProof.SetDModel
