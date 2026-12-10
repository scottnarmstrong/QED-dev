/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1SecondPhoton
public import QED.ThreeLoopE.SetEMastersI1PairRadial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Rationalized discriminant of the electron pairs

Replace the pair fraction by the weighted square of the two imbalances.
The exceptional equal-square slices have measure zero. The new fraction
is rational and the density keeps its absolute integrability.
-/

public section

open MeasureTheory Set Matrix Real
open scoped BigOperators

namespace QED.ThreeLoopE

/-- Solve w² = r u² + (1-r) v² for the pair fraction r. -/
@[expose] noncomputable def i1SquareFraction (z : Fin 4 → ℝ) : ℝ :=
  (z 1^2-z 3^2)/(z 2^2-z 3^2)

/-- Replace w by r, keeping the scale and the two imbalances. -/
@[expose] noncomputable def i1SquareFractionMap (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![z 0, i1SquareFraction z, z 2, z 3]

/-- Domain in the order total scale, weighted imbalance, first and second imbalance. -/
@[expose] def i1SquareRadialBox : Set (Fin 4 → ℝ) :=
  {z | 0 < z 1 ∧ z 2^2 ≠ z 3^2 ∧ i1SquareFractionMap z ∈ i1PairRadialBox}

private theorem measurable_i1SquareFraction : Measurable i1SquareFraction := by
  unfold i1SquareFraction
  exact (((measurable_pi_apply 1).pow_const 2).sub ((measurable_pi_apply 3).pow_const 2)).div
    (((measurable_pi_apply 2).pow_const 2).sub ((measurable_pi_apply 3).pow_const 2))

private theorem measurableSet_i1Square_ne :
    MeasurableSet {z : Fin 4 → ℝ | z 2^2 ≠ z 3^2} :=
  ((((measurable_pi_apply 2).pow_const 2).sub
    ((measurable_pi_apply 3).pow_const 2)) (measurableSet_singleton (0 : ℝ)).compl).congr
      (by ext z; exact sub_ne_zero)

private theorem measurable_i1SquareFractionMap : Measurable i1SquareFractionMap := by
  apply Measurable.of_eval
  intro i
  fin_cases i
  · exact measurable_pi_apply 0
  · exact measurable_i1SquareFraction
  · exact measurable_pi_apply 2
  · exact measurable_pi_apply 3

private theorem measurableSet_i1SquareRadialBox : MeasurableSet i1SquareRadialBox :=
  (measurableSet_lt measurable_const (measurable_pi_apply 1)).inter
    (measurableSet_i1Square_ne.inter (measurable_i1SquareFractionMap measurableSet_i1PairRadialBox))

private theorem ae_i1Square_ne :
    ∀ᵐ z ∂(volume : Measure (Fin 4 → ℝ)), z 2^2 ≠ z 3^2 := by
  have hp := measurePreserving_i1SplitLast 2
  rw [← hp.map_eq, (i1SplitLast 2).measurableEmbedding.ae_map_iff, Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae
    ((i1SplitLast 2).measurable measurableSet_i1Square_ne)).2
  filter_upwards with z
  filter_upwards [Measure.ae_ne (μ := (volume : Measure ℝ)) (z 2),
    Measure.ae_ne (μ := (volume : Measure ℝ)) (-z 2)] with t ht ht'
  rw [i1SplitLast_apply, show (2 : Fin 4) = (2 : Fin 3).castSucc from rfl, Fin.snoc_castSucc,
    show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
  intro he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he.symm with h | h
  · exact ht h
  · exact ht' h

private theorem image_i1SquareFractionMap :
    i1SquareFractionMap '' i1SquareRadialBox =
      i1PairRadialBox ∩ {z | z 2^2 ≠ z 3^2} := by
  ext z
  constructor
  · rintro ⟨x, ⟨_, hn, hbox⟩, rfl⟩
    exact ⟨hbox, hn⟩
  rintro ⟨hz, hn⟩
  have ⟨_, ⟨hr, hr'⟩, _, _⟩ := hz
  let d := z 1*z 2^2+(1-z 1)*z 3^2
  have hc : 0 < 1-z 1 := sub_pos.mpr hr'
  have hd : 0 < d := by
    by_cases h : z 2 = 0
    · have h' : z 3 ≠ 0 := by
        intro he
        exact hn (by rw [h, he])
      unfold d
      rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_add]
      exact mul_pos hc (sq_pos_of_ne_zero h')
    exact add_pos_of_pos_of_nonneg (mul_pos hr (sq_pos_of_ne_zero h))
      (mul_nonneg hc.le (sq_nonneg _))
  let x : Fin 4 → ℝ := ![z 0, sqrt d, z 2, z 3]
  have hfrac : i1SquareFraction x = z 1 := by
    unfold i1SquareFraction
    change ((sqrt d)^2-z 3^2)/(z 2^2-z 3^2) = z 1
    rw [sq_sqrt hd.le, div_eq_iff (sub_ne_zero.mpr hn)]
    unfold d
    ring
  have hmap : i1SquareFractionMap x = z := by
    funext i
    fin_cases i
    · rfl
    · exact hfrac
    · rfl
    · rfl
  exact ⟨x, ⟨sqrt_pos.mpr hd, hn, hmap ▸ hz⟩, hmap⟩

private theorem injOn_i1SquareFractionMap : InjOn i1SquareFractionMap i1SquareRadialBox := by
  rintro x ⟨hx, hn, _⟩ y ⟨hy, _, _⟩ he
  have h0 : x 0 = y 0 := congrFun he 0
  have h2 : x 2 = y 2 := congrFun he 2
  have h3 : x 3 = y 3 := congrFun he 3
  have hd : i1SquareFraction x = i1SquareFraction y := congrFun he 1
  unfold i1SquareFraction at hd
  rw [← h2, ← h3] at hd
  have hs : x 1^2 = y 1^2 := by
    have H := (div_left_inj' (sub_ne_zero.mpr hn)).mp hd
    linarith
  have h1 : x 1 = y 1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hh | hh
    · exact hh
    · linarith
  funext i
  fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3

private abbrev i1SquareProj (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i

private noncomputable def i1SquareRow (z : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ((z 2^2-z 3^2)^2)⁻¹ • ((z 2^2-z 3^2) •
    ((2*z 1) • i1SquareProj 1 - (2*z 3) • i1SquareProj 3) -
      (z 1^2-z 3^2) • ((2*z 2) • i1SquareProj 2 - (2*z 3) • i1SquareProj 3))

private theorem hasFDerivAt_i1SquareFraction (z : Fin 4 → ℝ) (hz : z 2^2 ≠ z 3^2) :
    HasFDerivAt i1SquareFraction (i1SquareRow z) z := by
  have h (i : Fin 4) : HasFDerivAt (fun x : Fin 4 → ℝ => x i) (i1SquareProj i) z :=
    (i1SquareProj i).hasFDerivAt
  have N := ((h 1).pow 2).sub ((h 3).pow 2)
  have D := ((h 2).pow 2).sub ((h 3).pow 2)
  have hinv := (hasFDerivAt_inv (sub_ne_zero.mpr hz)).comp z D
  have H : HasFDerivAt (fun x : Fin 4 → ℝ => (x 1^2-x 3^2) * (x 2^2-x 3^2)⁻¹)
      (i1SquareRow z) z := by
    refine (N.mul hinv).congr_fderiv ?_
    ext x
    simp [i1SquareRow, Function.comp_apply]
    field_simp [sub_ne_zero.mpr hz]
    ring
  rw [show i1SquareFraction = (fun x : Fin 4 → ℝ => (x 1^2-x 3^2) * (x 2^2-x 3^2)⁻¹) by
    funext x
    exact div_eq_mul_inv _ _]
  exact H

private noncomputable def i1SquareDeriv (z : Fin 4 → ℝ) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.id ℝ _ +
    (i1SquareRow z-i1SquareProj 1).smulRight (Pi.single 1 (1 : ℝ))

private theorem hasFDerivAt_i1SquareFractionMap (z : Fin 4 → ℝ) (hz : z 2^2 ≠ z 3^2) :
    HasFDerivAt i1SquareFractionMap (i1SquareDeriv z) z := by
  apply hasFDerivAt_pi''
  intro i
  have h0 (k : Fin 4) : HasFDerivAt (fun x : Fin 4 → ℝ => x k) (i1SquareProj k) z :=
    (i1SquareProj k).hasFDerivAt
  have h1 := hasFDerivAt_i1SquareFraction z hz
  fin_cases i
  · refine (h0 0).congr_fderiv ?_
    ext x
    simp [i1SquareDeriv]
  · refine h1.congr_fderiv ?_
    ext x
    simp [i1SquareDeriv]
  · refine (h0 2).congr_fderiv ?_
    ext x
    simp [i1SquareDeriv]
  · refine (h0 3).congr_fderiv ?_
    ext x
    simp [i1SquareDeriv]

private theorem matrix_i1SquareDeriv (z : Fin 4 → ℝ) :
    LinearMap.toMatrix' (i1SquareDeriv z : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) + replicateCol (Fin 1) (Pi.single 1 (1 : ℝ)) *
        replicateRow (Fin 1) (fun j => (i1SquareRow z-i1SquareProj 1) (Pi.single j 1)) := by
  ext i j
  rw [LinearMap.toMatrix'_apply]
  simp [i1SquareDeriv, Matrix.mul_apply, Pi.single_apply, Matrix.one_apply, mul_comm]

private theorem det_i1SquareDeriv (z : Fin 4 → ℝ) (hz : z 2^2 ≠ z 3^2) :
    (i1SquareDeriv z).det = 2*z 1/(z 2^2-z 3^2) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', matrix_i1SquareDeriv,
    det_one_add_mul_comm, Matrix.det_fin_one]
  simp [Matrix.mul_apply, i1SquareRow, Pi.single_apply]
  field_simp [sub_ne_zero.mpr hz]

/-- Positive Jacobian of the fractional change, before multiplying the pair-map Jacobian. -/
@[expose] noncomputable def i1SquareFractionJacobian (z : Fin 4 → ℝ) : ℝ :=
  |2*z 1/(z 2^2-z 3^2)|

/-- Replace the pair fraction by the rationalized weighted imbalance under the integral. -/
theorem i1SquareRadial_change (f : (Fin 4 → ℝ) → ℝ) (hf : IntegrableOn f i1PairRadialBox) :
    IntegrableOn (fun z => i1SquareFractionJacobian z * f (i1SquareFractionMap z))
      i1SquareRadialBox ∧
    (∫ x in i1PairRadialBox, f x) =
      ∫ z in i1SquareRadialBox, i1SquareFractionJacobian z * f (i1SquareFractionMap z) := by
  have hAE : i1PairRadialBox =ᵐ[volume] i1PairRadialBox ∩ {z | z 2^2 ≠ z 3^2} := by
    filter_upwards [ae_i1Square_ne] with z hz
    exact propext (by simp [hz])
  have hd (z : Fin 4 → ℝ) (hz : z ∈ i1SquareRadialBox) :
      HasFDerivWithinAt i1SquareFractionMap (i1SquareDeriv z) i1SquareRadialBox z :=
    (hasFDerivAt_i1SquareFractionMap z hz.2.1).hasFDerivWithinAt
  rw [setIntegral_congr_set hAE, ← image_i1SquareFractionMap,
    integral_image_eq_integral_abs_det_fderiv_smul volume
      measurableSet_i1SquareRadialBox hd injOn_i1SquareFractionMap]
  rw [IntegrableOn, Measure.restrict_congr_set hAE, ← IntegrableOn, ← image_i1SquareFractionMap,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      measurableSet_i1SquareRadialBox hd injOn_i1SquareFractionMap] at hf
  have he (z : Fin 4 → ℝ) (hz : z ∈ i1SquareRadialBox) :
      |(i1SquareDeriv z).det| • f (i1SquareFractionMap z) =
        i1SquareFractionJacobian z * f (i1SquareFractionMap z) := by
    rw [det_i1SquareDeriv z hz.2.1, i1SquareFractionJacobian, smul_eq_mul]
  exact ⟨hf.congr_fun he measurableSet_i1SquareRadialBox,
    setIntegral_congr_fun measurableSet_i1SquareRadialBox he⟩

/-- The projective period in the original four variables after rationalizing the pair fraction. -/
theorem i1PInt_zero_eq_squareRadialPeriod :
    i1PInt 0 =
      -((∫ z in i1SquareRadialBox, i1SquareFractionJacobian z *
        (i1PairRadialJacobian (i1SquareFractionMap z) *
          i1LastPhotonGrouped
            (i1UnitElectronSection (i1PairRadialMap (i1SquareFractionMap z)))) : ℝ) : ℂ) := by
  rw [i1PInt_zero_eq_pairRadialPeriod, (i1SquareRadial_change _
    (i1PairRadial_change _ integrableOn_i1UnitElectronPeriod).1).2]

end QED.ThreeLoopE
