/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1UpperSecondCentered
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Cancellation of the Laurent models at the second-large-pair endpoint

The finite direct dilogarithms cancel in pairs. The remaining model
polynomials are expressed in the logarithms of the local parameter
and the positive endpoint coefficients.
-/

public section

open Set Real

namespace QED.ThreeLoopE

/-- The nonzero square term common to the outside moment combinations. -/
@[expose] noncomputable def i1SecondSquare (u t : ℝ) : ℝ :=
  (2*log t+log (1+u))^2/2

/-- The other three centered square terms, which also occur in the first outside row. -/
@[expose] noncomputable def i1SecondThreeSquares (q t : ℝ) : ℝ :=
  (log t^2+(log t+log ((1-q)/q))^2-(log t-log q)^2)/2

/-- Signed positions for the two determinant and two correction groups, including the short rows. -/
@[expose] def i1SecondOutsideIndices : Fin 5 → Fin 14 × (Fin 4 → Fin 14) :=
  ![(9,![1,7,3,5]),(11,![0,5,1,4]),(12,![2,7,3,6]),(10,![0,3,1,2]),(13,![4,7,5,6])]

/-- The leading model for each signed outside group. -/
@[expose] noncomputable def i1SecondOutsideSum (p q u t : ℝ) (k : Fin 5) : ℝ :=
  ∑ i, i1FourPhotonLogSign i *
    i1SecondOutsideModel p q u t (i1SecondOutsideIndices k).1 ((i1SecondOutsideIndices k).2 i)

private theorem i1SecondCenterCoefficient {q u : ℝ} (hq : q ∈ Ioo 0 1) (hu : 0 < u) :
    let V := i1SecondLargePhotonLead 0 q u
    (V 0).2/(V 0).1 = 1 ∧ (V 6).2/(V 6).1 = (1-q)/q ∧
      (V 2).2/(V 2).1 = 1/q ∧ (V 4).2/(V 4).1 = 1+u := by
  have hq₀ := hq.1.ne'
  have hc := (sub_pos.mpr hq.2).ne'
  have hz := (add_pos zero_lt_one hu).ne'
  norm_num [i1SecondLargePhotonLead]
  constructor
  · exact hz
  constructor
  · field_simp [hq₀,hc,hz]
  constructor
  · field_simp [hq₀,hc,hz]
  · field_simp [hz]

/-- The centered row sum has four logarithmic squares, with the displayed signs. -/
theorem i1SecondCenteredSum_eq {p q u t : ℝ} (hq : q ∈ Ioo 0 1) (hu : 0 < u) :
    (∑ i : Fin 4, i1FourPhotonLogSign i*i1SecondCenteredModel p q u t
      (i1FourPhotonLogIndex 0 i)) = i1SecondThreeSquares q t-i1SecondSquare u t := by
  have hq₀ := hq.1.ne'
  obtain ⟨h0,h6,h2,h4⟩ := i1SecondCenterCoefficient hq hu
  norm_num [i1SecondLargePhotonLead] at h0 h6 h2 h4
  norm_num [Fin.sum_univ_four,i1FourPhotonLogSign,i1FourPhotonLogIndex,i1SecondCenteredModel,
    i1SecondSlopeOrder,i1SecondInterceptOrder,i1UpperSecondAffineOrder,i1SecondLargePhotonLead,
    i1BoundaryLogModel,i1SecondThreeSquares,i1SecondSquare,h0,h6,h2,h4,log_div one_ne_zero hq₀]
  ring

/-- The first outside row has the same first three squares as the centered row. -/
theorem i1SecondOutsideSum_zero_eq {p q u t : ℝ} (hq : q ∈ Ioo 0 1) :
    i1SecondOutsideSum p q u t 0 = i1SecondThreeSquares q t+π^2/6 := by
  have hq₀ := hq.1.ne'
  have hc := (sub_pos.mpr hq.2).ne'
  have E : q*(1-q)/(1-q)^2 = q/(1-q) := by field_simp [hc]
  have F : q*(1-q)/(1-q) = q := by field_simp [hc]
  norm_num [Fin.sum_univ_four,i1FourPhotonLogSign,i1SecondOutsideSum,i1SecondOutsideIndices,
    i1SecondOutsideModel,i1SecondSlopeOrder,i1SecondInterceptOrder,i1UpperSecondAffineOrder,
    i1SecondLargePhotonLead,i1BoundaryLogModel,i1SecondThreeSquares,E,F,
    log_div hq₀ hc,log_div hc hq₀]
  ring

private theorem i1Second_ratio_mul_cancel_two {x y z R : ℝ} (hz : z ≠ 0) :
    x*z/(y*z*R) = x/(y*R) := by
  rw [mul_comm x z, mul_comm y z, mul_assoc, mul_div_mul_left _ _ hz]

private theorem i1Second_ratio_cancel {z R : ℝ} (hz : z ≠ 0) :
    z/(z*R) = R⁻¹ := by
  calc
    z/(z*R) = z*1/(z*R) := by rw [mul_one]
    _ = R⁻¹ := by rw [mul_div_mul_left _ _ hz,one_div]

/-- The short row at root eleven supplies the negative of the fourth square and zeta term. -/
theorem i1SecondOutsideSum_one_eq {p q u t : ℝ} (hu : 0 < u) :
    i1SecondOutsideSum p q u t 1 = -i1SecondSquare u t-π^2/6 := by
  have hz := (add_pos zero_lt_one hu).ne'
  have E : (1+u)/(1+u)^2 = 1/(1+u) := by field_simp [hz]
  norm_num [Fin.sum_univ_four,i1FourPhotonLogSign,i1SecondOutsideSum,i1SecondOutsideIndices,
    i1SecondOutsideModel,i1SecondSlopeOrder,i1SecondInterceptOrder,i1UpperSecondAffineOrder,
    i1SecondLargePhotonLead,i1BoundaryLogModel,i1SecondSquare,E,
    i1Second_ratio_cancel hz,log_div one_ne_zero hz]
  ring

/-- The correction row at root twelve has zero leading model. -/
theorem i1SecondOutsideSum_two_eq {p q u t : ℝ} (hq : q ∈ Ioo 0 1) (hu : 0 < u) :
    i1SecondOutsideSum p q u t 2 = 0 := by
  have hc := (sub_pos.mpr hq.2).ne'
  have hz := (add_pos zero_lt_one hu).ne'
  norm_num [Fin.sum_univ_four,i1FourPhotonLogSign,i1SecondOutsideSum,i1SecondOutsideIndices,
    i1SecondOutsideModel,i1SecondSlopeOrder,i1SecondInterceptOrder,i1UpperSecondAffineOrder,
    i1SecondLargePhotonLead,i1BoundaryLogModel,
    i1Second_ratio_mul_cancel_two hz,log_mul hc hz,log_mul (pow_ne_zero 2 hc) hz]
  ring

/-- The short row at root ten has zero leading model. -/
theorem i1SecondOutsideSum_three_eq {p q u t : ℝ} (hq : q ∈ Ioo 0 1) (hu : 0 < u) :
    i1SecondOutsideSum p q u t 3 = 0 := by
  have hc := (sub_pos.mpr hq.2).ne'
  have hz := (add_pos zero_lt_one hu).ne'
  norm_num [Fin.sum_univ_four,i1FourPhotonLogSign,i1SecondOutsideSum,i1SecondOutsideIndices,
    i1SecondOutsideModel,i1SecondSlopeOrder,i1SecondInterceptOrder,i1UpperSecondAffineOrder,
    i1SecondLargePhotonLead,i1BoundaryLogModel,
    i1Second_ratio_cancel hz,i1Second_ratio_mul_cancel_two hz,log_mul hc hz]
  ring

/-- The correction row at root thirteen supplies the fourth square and zeta term. -/
theorem i1SecondOutsideSum_four_eq {p q u t : ℝ} (hq : q ∈ Ioo 0 1) (hu : 0 < u) :
    i1SecondOutsideSum p q u t 4 = i1SecondSquare u t+π^2/6 := by
  have hc := (sub_pos.mpr hq.2).ne'
  have hz := (add_pos zero_lt_one hu).ne'
  have E : (1+u)/(1+u)^2 = 1/(1+u) := by field_simp [hz]
  norm_num [Fin.sum_univ_four,i1FourPhotonLogSign,i1SecondOutsideSum,i1SecondOutsideIndices,
    i1SecondOutsideModel,i1SecondSlopeOrder,i1SecondInterceptOrder,i1UpperSecondAffineOrder,
    i1SecondLargePhotonLead,i1BoundaryLogModel,i1SecondSquare,E,
    i1Second_ratio_mul_cancel_two hz,log_mul (pow_ne_zero 2 hc) hz,log_div one_ne_zero hz]
  ring

end QED.ThreeLoopE
