/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelFamilySquare
public import QED.ChainProof.SetDModelGaussianTranslation
import QED.Integration.LoopWickSpatial

/-!
# Fixed-contour and centered family Gaussians

Completion of the square and translation of a polynomial Gaussian identify
the two integrals on the full positive-definite parameter domain.
-/

public section

open Complex Matrix MeasureTheory MvPolynomial
open QED.Integration.LoopParam QED.Integration.LoopWick

namespace QED.ChainProof.SetDModel

/-- Wick rotation as a linear map on flat complex coordinates. -/
@[expose] noncomputable def sdModelWickLinear (y : Fin 3 × Fin 4 → ℂ) :
    Fin 3 × Fin 4 → ℂ := fun j => if j.2 = 0 then I * y j else y j

/-- The linear combination of denominators at complex Wick coordinates. -/
@[expose] noncomputable def sdModelFamilyComplexExponent (z : Fin 9 → ℝ)
    (y : Fin 3 × Fin 4 → ℂ) : ℂ :=
  ∑ i, (z i : ℂ) * eval (sdModelWickLinear y) (sdModelFamilyDenPolynomial i)

/-- The linear combination of denominators on the fixed Wick contour. -/
@[expose] noncomputable def sdModelFamilyExponent (z : Fin 9 → ℝ)
    (x : Fin 3 × Fin 4 → ℝ) : ℂ :=
  ∑ i, (z i : ℂ) * eval (sdModelWickLinear (fun j => (x j : ℂ))) (sdModelFamilyDenPolynomial i)

/-- The energy shift in the flat real coordinates. -/
@[expose] noncomputable def sdModelFamilyFlatShift (z : Fin 9 → ℝ) :
    Fin 3 × Fin 4 → ℝ :=
  fun j => if j.2 = 0 then energyShift sdModelFamilyAlpha sdModelFamilyOffset z j.1 else 0

private theorem spatialShift_family_zero (z : Fin 9 → ℝ) (s : Fin 3) (c : Fin 3) :
    spatialShift sdModelFamilyAlpha sdModelFamilyOffset z s c = 0 := by
  simp [spatialShift, coefVec, sdModelFamilyOffset, mulVec, dotProduct]

private theorem family_shift_arg (z : Fin 9 → ℝ) (y : Fin 3 × Fin 4 → ℂ) (j : Fin 3 × Fin 4) :
    eval (sdModelWickLinear y) (sdModelFamilyCenteredVariable z j) =
      sdModelWickLinear (fun k => y k - I * (sdModelFamilyFlatShift z k : ℂ)) j := by
  obtain ⟨s, c⟩ := j
  induction c using Fin.cases with
  | zero =>
    simp [sdModelFamilyCenteredVariable, sdModelCenteredVariable, sdModelWickLinear,
      sdModelFamilyFlatShift,
      loopMomenta, mul_sub, ← mul_assoc, I_mul_I]
  | succ c =>
    simp [sdModelFamilyCenteredVariable, sdModelCenteredVariable, sdModelWickLinear,
      sdModelFamilyFlatShift,
      loopMomenta, spatialShift_family_zero, Fin.succ_ne_zero]

private theorem gaussianQuadratic_block (A : Matrix (Fin 3) (Fin 3) ℝ)
    (y : Fin 3 × Fin 4 → ℂ) :
    sdModelGaussianQuadratic (blockDiagonal fun _ : Fin 4 => A) y =
      ∑ i, ∑ j, (A i j : ℂ) * ∑ c : Fin 4, y (i, c) * y (j, c) := by
  simp only [sdModelGaussianQuadratic, Fintype.sum_prod_type, blockDiagonal_apply]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [apply_ite, ofReal_zero, ite_mul, zero_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [mul_assoc]

private theorem complexExponent_eq_shifted (z : Fin 9 → ℝ) (hz : ∑ i, z i ≠ 0)
    (hdet : symanzikU sdModelFamilyAlpha z ≠ 0) (x : Fin 3 × Fin 4 → ℂ) :
    sdModelFamilyComplexExponent z x =
      sdModelGaussianQuadratic
        (blockDiagonal fun _ : Fin 4 => symanzikMatrix sdModelFamilyAlpha z)
        (fun j => x j - I * (sdModelFamilyFlatShift z j : ℂ)) +
      (symanzikV sdModelFamilyAlpha sdModelFamilyOffset
        (fun i => (sdModelFamilyMass i : ℝ)) z : ℝ) := by
  have hh := congrArg (eval (sdModelWickLinear x))
    (sdModel_familyCompletedPolynomial_eq_of_sum_ne_zero z hz hdet)
  simp only [map_sum, map_mul, eval_C] at hh
  rw [sdModelFamilyComplexExponent, hh, gaussianQuadratic_block]
  simp only [sdModelFamilyCompletedPolynomial, map_sum, map_mul, eval_C, map_add, map_neg,
    family_shift_arg]
  congr 1
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  congr 1
  rw [Fin.sum_univ_succ]
  simp only [sdModelWickLinear, Fin.succ_ne_zero, ite_true, ite_false]
  congr 1
  calc
    _ = -(I ^ 2 * ((x (s, 0) - I * (sdModelFamilyFlatShift z (s, 0) : ℂ)) *
      (x (t, 0) - I * (sdModelFamilyFlatShift z (t, 0) : ℂ)))) := by ring
    _ = _ := by rw [I_sq, neg_one_mul, neg_neg]; rfl

/-- On the fixed contour the exponent is the complex translation of the
centered quadratic by its energy shift, plus the same constant remainder. -/
theorem sdModel_familyExponent_eq_shifted (z : Fin 9 → ℝ) (hz : ∑ i, z i ≠ 0)
    (hdet : symanzikU sdModelFamilyAlpha z ≠ 0) (x : Fin 3 × Fin 4 → ℝ) :
    sdModelFamilyExponent z x =
      sdModelGaussianQuadratic
        (blockDiagonal fun _ : Fin 4 => symanzikMatrix sdModelFamilyAlpha z)
        (fun j => (x j : ℂ) - I * (sdModelFamilyFlatShift z j : ℂ)) +
      (symanzikV sdModelFamilyAlpha sdModelFamilyOffset
        (fun i => (sdModelFamilyMass i : ℝ)) z : ℝ) :=
  complexExponent_eq_shifted z hz hdet (fun j => (x j : ℂ))

private theorem wickLinear_flat_shift (z : Fin 9 → ℝ) (x : Fin 3 × Fin 4 → ℝ) :
    sdModelWickLinear (fun j => (x j : ℂ) + I * (sdModelFamilyFlatShift z j : ℂ)) =
      sdModelFamilyWickArg z ((MeasurableEquiv.curry (Fin 3) (Fin 4) ℝ) x) := by
  funext j
  obtain ⟨s, c⟩ := j
  induction c using Fin.cases with
  | zero =>
    simp [sdModelFamilyWickArg, sdModelFamilyFlatShift, sdModelWickLinear, wickArg,
      loopMomenta, mul_add, ← mul_assoc, I_mul_I, sub_eq_add_neg, MeasurableEquiv.curry]
  | succ c =>
    simp [sdModelFamilyWickArg, sdModelFamilyFlatShift, sdModelWickLinear, wickArg,
      loopMomenta, spatialShift_family_zero, Fin.succ_ne_zero, MeasurableEquiv.curry]

private noncomputable def centeredPolynomial (b : Fin 3 × Fin 4 → ℝ)
    (P : MvPolynomial (Fin 3 × Fin 4) ℂ) : MvPolynomial (Fin 3 × Fin 4) ℂ :=
  eval₂Hom C
    (fun j => if j.2 = 0 then C I * (X j + C (I * (b j : ℂ)))
      else X j + C (I * (b j : ℂ))) P

private theorem eval_centeredPolynomial (b : Fin 3 × Fin 4 → ℝ)
    (P : MvPolynomial (Fin 3 × Fin 4) ℂ) (y : Fin 3 × Fin 4 → ℂ) :
    eval y (centeredPolynomial b P) =
      eval (sdModelWickLinear (fun j => y j + I * (b j : ℂ))) P := by
  rw [centeredPolynomial, map_eval₂Hom]
  simp only [coe_eval₂Hom, eval]
  congr 1
  · ext c
    exact eval₂_C _ _ _
  · funext j
    by_cases hj : j.2 = 0 <;> simp [hj, sdModelWickLinear]

/-- Integrating the Schwinger kernel on the fixed Wick contour agrees with
integrating the centered kernel and its shifted polynomial. -/
theorem sdModel_integral_familyGaussian_eq_centered
    (z : Fin 9 → ℝ) (hz : ∑ i, z i ≠ 0)
    (hA : (symanzikMatrix sdModelFamilyAlpha z).PosDef)
    (P : MvPolynomial (Fin 3 × Fin 4) ℂ) :
    (∫ x, eval (sdModelWickLinear (fun j => (x j : ℂ))) P *
      exp (-sdModelFamilyExponent z x)) =
      ∫ ℓ, eval (sdModelFamilyWickArg z ℓ) P *
        exp (-(euclQuad (symanzikMatrix sdModelFamilyAlpha z) ℓ +
          symanzikV sdModelFamilyAlpha sdModelFamilyOffset
            (fun i => (sdModelFamilyMass i : ℝ)) z : ℝ)) := by
  let A := symanzikMatrix sdModelFamilyAlpha z
  let B := blockDiagonal (fun _ : Fin 4 => A)
  let v := symanzikV sdModelFamilyAlpha sdModelFamilyOffset
    (fun i => (sdModelFamilyMass i : ℝ)) z
  let b := sdModelFamilyFlatShift z
  let e := MeasurableEquiv.curry (Fin 3) (Fin 4) ℝ
  have he : MeasurePreserving e volume volume := measurePreserving_loopWick_curry 3 4
  let P' := centeredPolynomial b P
  have hP (y : Fin 3 × Fin 4 → ℂ) :
      eval y P' = eval (sdModelWickLinear (fun j => y j + I * (b j : ℂ))) P :=
    eval_centeredPolynomial b P y
  have hquad (x : Fin 3 × Fin 4 → ℝ) :
      sdModelGaussianQuadratic B (fun j => (x j : ℂ)) = (euclQuad A (e x) : ℂ) := by
    rw [gaussianQuadratic_block]
    simp only [euclQuad, ofReal_sum, ofReal_mul]
    rfl
  have hT := sdModel_integral_gaussian_translate (posDef_blockDiagonal_loopWick hA) P' b (-I)
  simp only [hP, neg_mul, ← sub_eq_add_neg, sub_add_cancel, b, wickLinear_flat_shift] at hT
  rw [← he.integral_comp e.measurableEmbedding]
  change _ = ∫ x, eval _ P * exp (-((euclQuad A (e x) + v : ℝ) : ℂ))
  simp only [sdModel_familyExponent_eq_shifted z hz hA.det_pos.ne', ofReal_add, neg_add,
    exp_add, ← mul_assoc, integral_mul_const, ← hquad]
  exact congrArg (fun q : ℂ => q * exp (-(v : ℂ))) hT

/-- The family Gaussian integral is invariant under a fixed imaginary
translation of the Euclidean loop coordinates. -/
theorem sdModel_integral_familyGaussian_eq_contourShift
    (z : Fin 9 → ℝ) (hz : ∑ i, z i ≠ 0)
    (hA : (symanzikMatrix sdModelFamilyAlpha z).PosDef)
    (P : MvPolynomial (Fin 3 × Fin 4) ℂ) (b : Fin 3 × Fin 4 → ℝ) :
    (∫ x, eval (sdModelWickLinear (fun j => (x j : ℂ))) P * exp (-sdModelFamilyExponent z x)) =
      ∫ x : Fin 3 × Fin 4 → ℝ,
        eval (sdModelWickLinear (fun j => (x j : ℂ) + I * (b j : ℂ))) P *
          exp (-sdModelFamilyComplexExponent z (fun j => (x j : ℂ) + I * (b j : ℂ))) := by
  let A := symanzikMatrix sdModelFamilyAlpha z
  let B := blockDiagonal (fun _ : Fin 4 => A)
  let v := symanzikV sdModelFamilyAlpha sdModelFamilyOffset
    (fun i => (sdModelFamilyMass i : ℝ)) z
  let c := sdModelFamilyFlatShift z
  let P' := centeredPolynomial c P
  have h₀ := sdModel_integral_gaussian_translate (posDef_blockDiagonal_loopWick hA) P' c (-I)
  have h₁ := sdModel_integral_gaussian_translate (posDef_blockDiagonal_loopWick hA) P' (b - c) I
  have h := h₀.trans h₁.symm
  have harg (x : Fin 3 × Fin 4 → ℝ) (j : Fin 3 × Fin 4) :
      (x j : ℂ) + I * (((b - c) j : ℝ) : ℂ) + I * (c j : ℂ) =
        (x j : ℂ) + I * (b j : ℂ) := by
    simp only [Pi.sub_apply, ofReal_sub]
    ring
  have hquad (x : Fin 3 × Fin 4 → ℝ) :
      (fun j => (x j : ℂ) + I * (((b - c) j : ℝ) : ℂ)) =
        fun j => (x j : ℂ) + I * (b j : ℂ) - I * (sdModelFamilyFlatShift z j : ℂ) := by
    funext j
    simp only [Pi.sub_apply, ofReal_sub, c]
    ring
  simp only [P', eval_centeredPolynomial, neg_mul, ← sub_eq_add_neg, sub_add_cancel,
    harg] at h
  simp only [hquad] at h
  simp only [sdModel_familyExponent_eq_shifted z hz hA.det_pos.ne',
    complexExponent_eq_shifted z hz hA.det_pos.ne',
    neg_add, exp_add, ← mul_assoc, integral_mul_const]
  exact congrArg (fun q : ℂ => q * exp (-(v : ℂ))) h

end QED.ChainProof.SetDModel
