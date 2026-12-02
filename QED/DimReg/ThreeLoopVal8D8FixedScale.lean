/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopVal8D8SunriseChange

/-!
# Fixing the last Schwinger parameter in a three-line subintegral

The last parameter is the scale. The two remaining coordinates are their
ratios to that scale, with Jacobian equal to the scale squared.
-/

public section

open MeasureTheory Set Matrix

namespace QED.DimReg

/-- Multiply the first two coordinates by the third, holding the third fixed. -/
@[expose]
def d8FixedScale (x : Fin 3 → ℝ) : Fin 3 → ℝ := ![x 2 * x 0, x 2 * x 1, x 2]

private noncomputable def d8FixedInv (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 / x 2, x 1 / x 2, x 2]

private theorem d8FixedScale_inv {x : Fin 3 → ℝ} (h : x 2 ≠ 0) :
    d8FixedScale (d8FixedInv x) = x := by
  funext i
  fin_cases i
  · change x 2 * (x 0 / x 2) = x 0
    field_simp
  · change x 2 * (x 1 / x 2) = x 1
    field_simp
  · rfl

private theorem d8FixedInv_scale {x : Fin 3 → ℝ} (h : x 2 ≠ 0) :
    d8FixedInv (d8FixedScale x) = x := by
  funext i
  fin_cases i
  · change x 2 * x 0 / x 2 = x 0
    field_simp
  · change x 2 * x 1 / x 2 = x 1
    field_simp
  · rfl

private theorem d8FixedScale_inj : InjOn d8FixedScale (posOrthant 3) := by
  intro x hx y hy he
  rw [← d8FixedInv_scale ((mem_posOrthant.mp hx 2).ne'),
    ← d8FixedInv_scale ((mem_posOrthant.mp hy 2).ne'), he]

private theorem d8FixedScale_image : d8FixedScale '' posOrthant 3 = posOrthant 3 := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have H := mem_posOrthant.mp hy
    refine mem_posOrthant.mpr fun i => ?_
    fin_cases i
    · exact mul_pos (H 2) (H 0)
    · exact mul_pos (H 2) (H 1)
    · exact H 2
  · intro hx
    have H := mem_posOrthant.mp hx
    refine ⟨d8FixedInv x, mem_posOrthant.mpr (fun i => ?_), d8FixedScale_inv (H 2).ne'⟩
    fin_cases i
    · exact div_pos (H 0) (H 2)
    · exact div_pos (H 1) (H 2)
    · exact H 2

private def d8FixedMatrix (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![x 2, 0, x 0; 0, x 2, x 1; 0, 0, 1]

private noncomputable def d8FixedDeriv (x : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (d8FixedMatrix x))

private theorem d8Fixed_hasFDerivAt (x : Fin 3 → ℝ) :
    HasFDerivAt d8FixedScale (d8FixedDeriv x) x := by
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) x
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) x
  have h2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) x
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · refine (h2.mul h0).congr_fderiv ?_
    ext v
    norm_num [d8FixedDeriv, d8FixedMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · refine (h2.mul h1).congr_fderiv ?_
    ext v
    norm_num [d8FixedDeriv, d8FixedMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · refine h2.congr_fderiv ?_
    ext v
    norm_num [d8FixedDeriv, d8FixedMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem d8Fixed_det (x : Fin 3 → ℝ) : |(d8FixedDeriv x).det| = x 2 ^ 2 := by
  rw [d8FixedDeriv, ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap,
    LinearMap.det_toLin', Matrix.det_fin_three]
  simp [d8FixedMatrix, ← pow_two]

/-- Fixing the third coordinate preserves the integral with the squared scale Jacobian. -/
theorem d8_fixed_scale_change (f : (Fin 3 → ℝ) → ℂ) :
    (IntegrableOn f (posOrthant 3) ↔
      IntegrableOn (fun x => (x 2 ^ 2 : ℝ) • f (d8FixedScale x)) (posOrthant 3)) ∧
    (∫ x in posOrthant 3, f x) = ∫ x in posOrthant 3, (x 2 ^ 2 : ℝ) • f (d8FixedScale x) := by
  have hM := measurableSet_posOrthant 3
  have hd : ∀ x ∈ posOrthant 3, HasFDerivWithinAt d8FixedScale (d8FixedDeriv x) (posOrthant 3) x :=
    fun x _ => (d8Fixed_hasFDerivAt x).hasFDerivWithinAt
  constructor
  · rw [← d8FixedScale_image, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      hM hd d8FixedScale_inj]
    simp_rw [d8Fixed_det, d8FixedScale_image]
  · rw [← d8FixedScale_image, integral_image_eq_integral_abs_det_fderiv_smul volume hM hd
      d8FixedScale_inj]
    simp_rw [d8Fixed_det, d8FixedScale_image]

end QED.DimReg
