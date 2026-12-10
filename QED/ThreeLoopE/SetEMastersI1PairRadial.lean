/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1SecondPhoton
public import QED.ThreeLoopE.SetEMastersI1UnitElectronPeriod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Pair sums in the electron period

The four positive electron variables are represented by their total scale,
one pair fraction, and two signed imbalances. This separates the radial
variable used in the rationalization of the last dilogarithmic arguments.
-/

public section

open MeasureTheory Set Matrix
open scoped BigOperators

namespace QED.ThreeLoopE

/-- Domain in the order total scale, pair fraction, first and second imbalance. -/
@[expose] def i1PairRadialBox : Set (Fin 4 → ℝ) :=
  {z | 0 < z 0 ∧ z 1 ∈ Ioo (0 : ℝ) 1 ∧ z 2 ∈ Ioo (-1 : ℝ) 1 ∧ z 3 ∈ Ioo (-1 : ℝ) 1}

/-- The domain of the radial-pair coordinates is measurable. -/
theorem measurableSet_i1PairRadialBox : MeasurableSet i1PairRadialBox :=
  (measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
    (((measurable_pi_apply 1) measurableSet_Ioo).inter
      (((measurable_pi_apply 2) measurableSet_Ioo).inter
        ((measurable_pi_apply 3) measurableSet_Ioo)))

/-- The projective electron coordinates in terms of pair sums and imbalances. -/
@[expose] noncomputable def i1PairRadialMap (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![z 0 * z 1 * (1 + z 2)/2, z 0*(1-z 1)*(1+z 3)/2,
    z 0 * z 1 * (1-z 2)/2, z 0*(1-z 1)*(1-z 3)/2]

/-- The positive Jacobian factor of the electron pair map. -/
@[expose] noncomputable def i1PairRadialJacobian (z : Fin 4 → ℝ) : ℝ := z 0^3*z 1*(1-z 1)/4

private theorem i1PairRadialMap_pos {z : Fin 4 → ℝ} (hz : z ∈ i1PairRadialBox) :
    i1PairRadialMap z ∈ i1PositiveOrthant 4 := by
  obtain ⟨hs, ⟨hr, hr'⟩, ⟨hu, hu'⟩, ⟨hv, hv'⟩⟩ := hz
  have hr'' : 0 < 1-z 1 := sub_pos.mpr hr'
  have huPlus : 0 < 1+z 2 := by linarith
  have hvPlus : 0 < 1+z 3 := by linarith
  have huMinus : 0 < 1-z 2 := sub_pos.mpr hu'
  have hvMinus : 0 < 1-z 3 := sub_pos.mpr hv'
  intro i
  fin_cases i <;> simp [i1PairRadialMap] <;> positivity

private noncomputable def i1PairRadialInv (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let a := x 0+x 2
  let b := x 1+x 3
  ![a+b,a/(a+b),(x 0-x 2)/a,(x 1-x 3)/b]

private theorem i1PairRadialInv_mem {x : Fin 4 → ℝ} (hx : x ∈ i1PositiveOrthant 4) :
    i1PairRadialInv x ∈ i1PairRadialBox := by
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  have ha := add_pos h0 h2
  have hb := add_pos h1 h3
  have hab := add_pos ha hb
  simp [i1PairRadialBox, i1PairRadialInv, mem_Ioo]
  refine ⟨hab, ⟨div_pos ha hab, (div_lt_one hab).2 (by linarith)⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (lt_div_iff₀ ha).2 (by linarith)
  · exact (div_lt_one ha).2 (by linarith)
  · exact (lt_div_iff₀ hb).2 (by linarith)
  · exact (div_lt_one hb).2 (by linarith)

private theorem i1PairRadialMap_inv {x : Fin 4 → ℝ} (hx : x ∈ i1PositiveOrthant 4) :
    i1PairRadialMap (i1PairRadialInv x) = x := by
  have ha := add_pos (hx 0) (hx 2)
  have hb := add_pos (hx 1) (hx 3)
  have hs := add_pos ha hb
  funext i
  fin_cases i <;> simp [i1PairRadialMap, i1PairRadialInv] <;>
    field_simp [ha.ne', hb.ne', hs.ne'] <;> ring

private theorem i1PairRadialInv_map {z : Fin 4 → ℝ} (hz : z ∈ i1PairRadialBox) :
    i1PairRadialInv (i1PairRadialMap z) = z := by
  obtain ⟨hs, ⟨hr, hr'⟩, _, _⟩ := hz
  have hr'' : 1-z 1 ≠ 0 := (sub_pos.mpr hr').ne'
  let x := i1PairRadialMap z
  have ha : x 0 + x 2 = z 0*z 1 := by simp [x, i1PairRadialMap]; ring
  have hb : x 1 + x 3 = z 0*(1-z 1) := by simp [x, i1PairRadialMap]; ring
  have hd : x 0 - x 2 = z 0*z 1*z 2 := by simp [x, i1PairRadialMap]; ring
  have he : x 1 - x 3 = z 0*(1-z 1)*z 3 := by simp [x, i1PairRadialMap]; ring
  have hsum : z 0*z 1+z 0*(1-z 1)=z 0 := by ring
  change i1PairRadialInv x = _
  unfold i1PairRadialInv
  dsimp only
  rw [ha,hb,hd,he,hsum]
  funext i
  fin_cases i <;> simp [hs.ne',hr.ne',hr'']

private theorem injOn_i1PairRadialMap : InjOn i1PairRadialMap i1PairRadialBox := by
  intro x hx y hy he
  simpa only [i1PairRadialInv_map hx, i1PairRadialInv_map hy] using congrArg i1PairRadialInv he

private theorem image_i1PairRadialMap :
    i1PairRadialMap '' i1PairRadialBox = i1PositiveOrthant 4 := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact i1PairRadialMap_pos hy
  intro hx
  exact ⟨i1PairRadialInv x, i1PairRadialInv_mem hx, i1PairRadialMap_inv hx⟩

private abbrev i1RadialProj (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i

private noncomputable def i1RadialRow (z : Fin 4 → ℝ) (i : Fin 4) :
    (Fin 4 → ℝ) →L[ℝ] ℝ :=
  let s := z 0
  let r := z 1
  let u := z 2
  let v := z 3
  ![(r*(1+u)/2) • i1RadialProj 0 + (s*(1+u)/2) • i1RadialProj 1 +
      (s*r/2) • i1RadialProj 2,
    ((1-r)*(1+v)/2) • i1RadialProj 0 - (s*(1+v)/2) • i1RadialProj 1 +
      (s*(1-r)/2) • i1RadialProj 3,
    (r*(1-u)/2) • i1RadialProj 0 + (s*(1-u)/2) • i1RadialProj 1 -
      (s*r/2) • i1RadialProj 2,
    ((1-r)*(1-v)/2) • i1RadialProj 0 - (s*(1-v)/2) • i1RadialProj 1 -
      (s*(1-r)/2) • i1RadialProj 3] i

private noncomputable def i1PairRadialDeriv (z : Fin 4 → ℝ) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi (i1RadialRow z)

private theorem hasFDerivAt_i1PairRadialMap (z : Fin 4 → ℝ) :
    HasFDerivAt i1PairRadialMap (i1PairRadialDeriv z) z := by
  have H (i : Fin 4) : HasFDerivAt (fun x : Fin 4 → ℝ => x i) (i1RadialProj i) z :=
    (i1RadialProj i).hasFDerivAt
  have h0 := (((H 0).mul (H 1)).mul ((H 2).const_add 1)).const_mul (2 : ℝ)⁻¹
  have h1 := (((H 0).mul ((H 1).const_sub 1)).mul ((H 3).const_add 1)).const_mul (2 : ℝ)⁻¹
  have h2 := (((H 0).mul (H 1)).mul ((H 2).const_sub 1)).const_mul (2 : ℝ)⁻¹
  have h3 := (((H 0).mul ((H 1).const_sub 1)).mul ((H 3).const_sub 1)).const_mul (2 : ℝ)⁻¹
  unfold i1PairRadialDeriv
  apply hasFDerivAt_pi.mpr
  intro i
  fin_cases i
  · have H0 : HasFDerivAt (fun x : Fin 4 → ℝ => (2 : ℝ)⁻¹ * (x 0*x 1*(1+x 2)))
        (i1RadialRow z 0) z := h0.congr_fderiv (by ext x; simp [i1RadialRow]; ring)
    simpa [i1PairRadialMap, div_eq_mul_inv, mul_comm] using H0
  · have H1 : HasFDerivAt (fun x : Fin 4 → ℝ => (2 : ℝ)⁻¹ * (x 0*(1-x 1)*(1+x 3)))
        (i1RadialRow z 1) z := h1.congr_fderiv (by ext x; simp [i1RadialRow]; ring)
    simpa [i1PairRadialMap, div_eq_mul_inv, mul_comm] using H1
  · have H2 : HasFDerivAt (fun x : Fin 4 → ℝ => (2 : ℝ)⁻¹ * (x 0*x 1*(1-x 2)))
        (i1RadialRow z 2) z := h2.congr_fderiv (by ext x; simp [i1RadialRow]; ring)
    simpa [i1PairRadialMap, div_eq_mul_inv, mul_comm] using H2
  · have H3 : HasFDerivAt (fun x : Fin 4 → ℝ => (2 : ℝ)⁻¹ * (x 0*(1-x 1)*(1-x 3)))
        (i1RadialRow z 3) z := h3.congr_fderiv (by ext x; simp [i1RadialRow]; ring)
    simpa [i1PairRadialMap, div_eq_mul_inv, mul_comm] using H3

private theorem matrix_i1PairRadialDeriv (z : Fin 4 → ℝ) :
    LinearMap.toMatrix' (i1PairRadialDeriv z : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) =
      !![z 1*(1+z 2)/2, z 0*(1+z 2)/2, z 0*z 1/2, 0;
        (1-z 1)*(1+z 3)/2, -z 0*(1+z 3)/2, 0, z 0*(1-z 1)/2;
        z 1*(1-z 2)/2, z 0*(1-z 2)/2, -z 0*z 1/2, 0;
        (1-z 1)*(1-z 3)/2, -z 0*(1-z 3)/2, 0, -z 0*(1-z 1)/2] := by
  ext i j
  rw [LinearMap.toMatrix'_apply]
  fin_cases i <;> fin_cases j <;> simp [i1PairRadialDeriv, i1RadialRow] <;> ring

private theorem det_i1PairRadialDeriv (z : Fin 4 → ℝ) :
    (i1PairRadialDeriv z).det = -i1PairRadialJacobian z := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', matrix_i1PairRadialDeriv,
    Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, i1PairRadialJacobian, Matrix.submatrix_apply,
    Fin.succAbove]
  ring

/-- Change from the four positive electron parameters to scale, fraction and imbalances. -/
theorem i1PairRadial_change (f : (Fin 4 → ℝ) → ℝ)
    (hf : IntegrableOn f (i1PositiveOrthant 4)) :
    IntegrableOn (fun z => i1PairRadialJacobian z * f (i1PairRadialMap z)) i1PairRadialBox ∧
    (∫ x in i1PositiveOrthant 4, f x) =
      ∫ z in i1PairRadialBox, i1PairRadialJacobian z * f (i1PairRadialMap z) := by
  have H (z : Fin 4 → ℝ) (_ : z ∈ i1PairRadialBox) :
      HasFDerivWithinAt i1PairRadialMap (i1PairRadialDeriv z) i1PairRadialBox z :=
    (hasFDerivAt_i1PairRadialMap z).hasFDerivWithinAt
  rw [← image_i1PairRadialMap,
    integral_image_eq_integral_abs_det_fderiv_smul volume
      measurableSet_i1PairRadialBox H injOn_i1PairRadialMap]
  rw [← image_i1PairRadialMap,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      measurableSet_i1PairRadialBox H injOn_i1PairRadialMap] at hf
  have he (z : Fin 4 → ℝ) (hz : z ∈ i1PairRadialBox) :
      |(i1PairRadialDeriv z).det| • f (i1PairRadialMap z) =
        i1PairRadialJacobian z * f (i1PairRadialMap z) := by
    obtain ⟨hs, ⟨hr, hr'⟩, _, _⟩ := hz
    have hr'' := sub_pos.mpr hr'
    rw [det_i1PairRadialDeriv, abs_neg, abs_of_nonneg, smul_eq_mul]
    unfold i1PairRadialJacobian
    positivity
  exact ⟨hf.congr_fun he measurableSet_i1PairRadialBox,
    setIntegral_congr_fun measurableSet_i1PairRadialBox he⟩

/-- The grouped electron period in radial-pair coordinates. -/
theorem i1PInt_zero_eq_pairRadialPeriod :
    i1PInt 0 =
      -((∫ z in i1PairRadialBox, i1PairRadialJacobian z *
        i1LastPhotonGrouped (i1UnitElectronSection (i1PairRadialMap z)) : ℝ) : ℂ) := by
  rw [i1PInt_zero_eq_unitElectronPeriod,
    (i1PairRadial_change _ integrableOn_i1UnitElectronPeriod).2]

end QED.ThreeLoopE
