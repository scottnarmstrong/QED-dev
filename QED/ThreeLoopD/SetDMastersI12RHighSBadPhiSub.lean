/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadRegular
import QED.ThreeLoopD.SetDMastersI12RHighSDom
import QED.ThreeLoopD.SetDMastersI12RestBounds

/-!
# Set (d), master I₁₂: a common bound for the ratio subtraction

Homogeneity turns the large-ratio subtraction into the difference at a
small inverse ratio. A common power majorizes both ratio regimes.
The fixed-scale moment also reduces to a divided difference of a power.
-/

public section

open Complex

namespace QED.ThreeLoopD

/-- Uniform power bound for the subtracted homogeneous kernel on a complex disc. -/
theorem norm_i12HSBadPhiSub_le {ε : ℂ} (hε : ‖ε‖ < 1 / 100) {r : ℝ} (hr : 0 < r) :
    ‖i12HSBadPhiSub ε r‖ ≤ 27 * r ^ (-(1 / 4) : ℝ) := by
  obtain ⟨he, -, -, ha, -⟩ := i12_eps_facts hε
  rcases le_total r 1 with h | h
  · have hP := norm_i12Phi0_le_right hε hr one_pos h le_rfl
    rw [Real.sqrt_one, div_one] at hP
    have hu : 1 ≤ r ^ (-(1 / 4) : ℝ) := by
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr h (by norm_num)
    have hV : ‖(r : ℂ) ^ (-3 * ε)‖ ≤ r ^ (-(1 / 4) : ℝ) := by
      rw [norm_cpow_eq_rpow_re_of_pos hr]
      refine Real.rpow_le_rpow_of_exponent_ge hr h ?_
      simp only [neg_mul, neg_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
      linarith [(abs_le.mp he).2]
    unfold i12HSBadPhiSub
    calc
      _ ≤ ‖i12Phi0 ε r 1‖ + ‖2 - 3 * ε‖ * ‖(r : ℂ) ^ (-3 * ε)‖ := by
        rw [← norm_mul]
        exact norm_sub_le _ _
      _ ≤ 24 * r ^ (-(1 / 4) : ℝ) + 3 * r ^ (-(1 / 4) : ℝ) :=
        add_le_add (hP.trans (by linarith)) (mul_le_mul ha hV (norm_nonneg _) (by norm_num))
      _ = _ := by ring
  · have hr' : 0 < 1 / r := one_div_pos.mpr hr
    have hr₁ : 1 / r ≤ 1 := (div_le_one hr).2 h
    have hb := norm_i12Phi0_sub_le' hε one_pos hr' le_rfl hr₁
    rw [ofReal_one, one_cpow, mul_one, div_one] at hb
    have hE : i12HSBadPhiSub ε r =
        (r : ℂ) ^ (-3 * ε) * (i12Phi0 ε 1 (1 / r) - (2 - 3 * ε)) := by
      unfold i12HSBadPhiSub
      rw [i12HS_phi0_scale ε hr one_pos]
      ring
    rw [hE, norm_mul]
    calc
      _ ≤ r ^ (1 / 16 : ℝ) * (27 * √(1 / r)) :=
        mul_le_mul (i12HS_norm_cpow_ge_one hε h) hb (norm_nonneg _) (by positivity)
      _ = 27 * r ^ (-(7 / 16) : ℝ) := by
        rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one, i12_inv_sqrt_eq hr,
          ← mul_assoc, mul_comm _ 27, mul_assoc, ← Real.rpow_add hr]
        congr 1
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le h (by norm_num)) (by norm_num)

/-- At zero regulator the homogeneous kernel and the removed power coincide. -/
theorem i12HSBadPhiSub_zero {r : ℝ} (hr : 0 < r) : i12HSBadPhiSub 0 r = 0 := by
  unfold i12HSBadPhiSub i12Phi0
  simp only [mul_zero, sub_zero, cpow_zero, mul_one, ofReal_one, ofReal_add,
    cpow_two]
  field_simp [ofReal_ne_zero.mpr hr.ne']
  ring

/-- The scale moment is a divided difference, with the same totalized value at zero. -/
theorem i12HSFaceTailMoment_eq_pow_sub (ε : ℂ) {r : ℝ} (hr : 0 < r) :
    i12HSFaceTailMoment ε r =
      ((((1 + i12H 0 * r : ℝ) : ℂ) ^ ε) - 1) /
        (((i12H 0 * r : ℝ) : ℂ) * (1 - ε) * ε) := by
  let y := i12H 0 * r
  have hh : 0 < i12H 0 := by norm_num [i12H]
  have hy : 0 < y := mul_pos hh hr
  have hp : 0 < 1 + y := by positivity
  have hyC := ofReal_ne_zero.mpr hy.ne'
  have hpC := ofReal_ne_zero.mpr hp.ne'
  have hP : ((1 + y : ℝ) : ℂ) ^ ε =
      ((1 + y : ℝ) : ℂ) ^ (ε - 1) * ((1 + y : ℝ) : ℂ) := by
    simpa only [sub_add_cancel, cpow_one] using cpow_add (ε - 1) 1 hpC
  unfold i12HSFaceTailMoment
  change (((((1 + y : ℝ) : ℂ) ^ (ε - 1)) -
    (1 - ((1 + y : ℝ) : ℂ) ^ (ε - 1)) / (y : ℂ)) / ((1 - ε) * ε)) =
      ((((1 + y : ℝ) : ℂ) ^ ε) - 1) / ((y : ℂ) * (1 - ε) * ε)
  rcases eq_or_ne ε 0 with rfl | hε
  · simp
  rcases eq_or_ne ε 1 with rfl | h1
  · simp
  have hD : 1 - ε ≠ 0 := sub_ne_zero.mpr h1.symm
  rw [hP, ofReal_add, ofReal_one]
  field_simp
  ring

end QED.ThreeLoopD
