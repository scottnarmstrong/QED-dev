/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadFaceOuter
import QED.ThreeLoopD.SetDMastersI12RHighPt

/-!
# Set (d), master I₁₂: coefficients of the regular face at fixed ratio

The subtracted homogeneous factor has zero constant term. The other
factor is the product of a geometric series, an exponential, and an
exponential divided difference.
-/

public section

open Set Complex

namespace QED.ThreeLoopD

/-- Coefficient of the subtracted power in the fixed-scale face. -/
@[expose] noncomputable def i12HSBadFacePhiC (r : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else
    (r + 1) ^ 2 / r * (-3 * Real.log (r + 1)) ^ n / n.factorial -
      (r + 2) * (-3 * Real.log r) ^ n / n.factorial +
      3 * (-3 * Real.log r) ^ (n - 1) / (n - 1).factorial

private theorem i12HSBadFacePhi_exp (ε : ℂ) {r : ℝ} (hr : 0 < r) :
    i12HSBadPhiSub ε r =
      (((r + 1) ^ 2 / r : ℝ) : ℂ) * exp (((-3 * Real.log (r + 1) : ℝ) : ℂ) * ε) -
        ((r + 2 : ℝ) : ℂ) * exp (((-3 * Real.log r : ℝ) : ℂ) * ε) - (r : ℂ)⁻¹ +
        3 * (ε * exp (((-3 * Real.log r : ℝ) : ℂ) * ε)) := by
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  unfold i12HSBadPhiSub i12Phi0
  rw [i12_cpow_two_sub_three_mul (by positivity : 0 < r + 1),
    i12_cpow_two_sub_three_mul hr, i12_cpow_neg_three_mul hr, mul_one, ofReal_one, one_cpow]
  push_cast
  field_simp [hr']
  ring

theorem i12HSBadFacePhi_coeff {r : ℝ} (hr : 0 < r) (n : ℕ) :
    i12HSBadCoeff (fun e => i12HSBadPhiSub e r) n = (i12HSBadFacePhiC r n : ℂ) := by
  have h : (fun e => i12HSBadPhiSub e r) = _ := funext fun e => i12HSBadFacePhi_exp e hr
  rw [h, i12HSBadCoeff_add (by fun_prop) (by fun_prop),
    i12HSBadCoeff_sub (by fun_prop) analyticAt_const,
    i12HSBadCoeff_sub (by fun_prop) (by fun_prop)]
  simp only [i12HSBadCoeff_const_mul, i12HSBadCoeff_exp, i12HSBadCoeff_const]
  cases n with
  | zero =>
    simp only [i12HSBadCoeff_zero, zero_mul, ite_true, i12HSBadFacePhiC, ofReal_zero, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    push_cast
    field_simp [ofReal_ne_zero.mpr hr.ne']
    ring
  | succ n =>
    rw [i12HSBadCoeff_id_mul (by fun_prop)]
    simp only [i12HSBadCoeff_exp, i12HSBadFacePhiC, Nat.succ_ne_zero, ite_false, sub_zero,
      Nat.add_sub_cancel]
    push_cast
    ring

/-- Coefficient of the remaining factors, with 1 / (r/2) removed. -/
@[expose] noncomputable def i12HSBadFaceMomentC (r : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    (∑ j ∈ Finset.range (i + 1), Real.log r ^ j / j.factorial) *
      Real.log (1 + r / 2) ^ (n - i + 1) / (n - i + 1).factorial

private noncomputable def i12HSBadFaceMomentForm (r : ℝ) (e : ℂ) : ℂ :=
  (exp ((Real.log r : ℂ) * e) * (1 - 1 * e)⁻¹) *
    dslope (fun z : ℂ => exp ((Real.log (1 + r / 2) : ℂ) * z)) 0 e

private theorem i12HSBadFaceMomentForm_analytic (r : ℝ) :
    AnalyticAt ℂ (i12HSBadFaceMomentForm r) 0 :=
  (AnalyticAt.mul (by fun_prop) (analyticAt_i12HSBadGeom 1)).mul
    (analyticAt_i12HSBadExpSlope _)

private theorem i12HSBadFaceMomentForm_coeff (r : ℝ) (n : ℕ) :
    i12HSBadCoeff (i12HSBadFaceMomentForm r) n = (i12HSBadFaceMomentC r n : ℂ) := by
  unfold i12HSBadFaceMomentForm i12HSBadFaceMomentC
  have ha : AnalyticAt ℂ (fun e => exp ((Real.log r : ℂ) * e) * (1 - 1 * e)⁻¹) 0 := by
    fun_prop (disch := norm_num)
  rw [i12HSBadCoeff_mul ha (analyticAt_i12HSBadExpSlope _)]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  rw [i12HSBadCoeff_mul (by fun_prop) (analyticAt_i12HSBadGeom 1), i12HSBadCoeff_expSlope]
  simp only [i12HSBadCoeff_exp, i12HSBadCoeff_geom, one_pow, mul_one, mul_div_assoc]

private theorem i12HSBadFaceOuter_eq_form (ε : ℂ) {r : ℝ} (hr : 0 < r) :
    i12HSBadFaceOuter ε r =
      (((r / 2 : ℝ) : ℂ)⁻¹) * (i12HSBadPhiSub ε r * i12HSBadFaceMomentForm r ε) := by
  have hy : i12H 0 * r = r / 2 := by unfold i12H; norm_num; ring
  unfold i12HSBadFaceOuter i12HSBadFaceNumKernel i12HSBadFaceMomentEntire
    i12HSBadFaceMomentForm
  simp only [hy, one_mul, i12_cpow_self hr]
  ring

/-- The absolutely convergent integrand in the face Taylor coefficient. -/
theorem i12HSBadFaceOuter_coeff {r : ℝ} (hr : 0 < r) (n : ℕ) :
    i12HSBadCoeff (fun e => i12HSBadFaceOuter e r) n =
      (((r / 2)⁻¹ * ∑ i ∈ Finset.range (n + 1),
        i12HSBadFacePhiC r i * i12HSBadFaceMomentC r (n - i) : ℝ) : ℂ) := by
  have h : (fun e => i12HSBadFaceOuter e r) = _ :=
    funext fun e => i12HSBadFaceOuter_eq_form e hr
  rw [h, i12HSBadCoeff_const_mul,
    i12HSBadCoeff_mul (analyticAt_i12HSBadPhiSub hr 0) (i12HSBadFaceMomentForm_analytic r)]
  push_cast
  simp only [i12HSBadFacePhi_coeff hr, i12HSBadFaceMomentForm_coeff]

end QED.ThreeLoopD
