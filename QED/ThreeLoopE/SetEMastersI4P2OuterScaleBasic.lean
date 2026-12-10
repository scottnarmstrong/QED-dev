/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2ScaleBasis
public import QED.ThreeLoopE.SetEMastersI4P1OuterDilog

/-!
# Set (e), master I₄: elementary scale moments in the reciprocal alphabet

A single real-dilogarithm expression works on both sides of the
sign split for distinct affine slopes. The diagonal mixed moment
and the squared scale logarithm have simpler endpoint values.
-/

@[expose] public section

open Set Real MeasureTheory QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

theorem i4_p2_outer_scale_mixed_explicit {a b : ℝ} (ha : a < 1) (hb : b < 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b) :
    i4ScaleMixedValue a b =
      (-log ((a - b) / a) * log (1 - a) +
        i4RealDilog (b / (b - a) * (1 - a)) - i4RealDilog (b / (b - a))) / a := by
  let X (s : ℝ) := 1 - a * s
  let Y (s : ℝ) := 1 - b * s
  let c := (a - b) / a
  let q := b / (b - a)
  let F (s : ℝ) := (-log c * log (X s) + i4RealDilog (q * X s)) / a
  have hc : c ≠ 0 := div_ne_zero (sub_ne_zero.mpr hab) ha0
  have hq : q ≠ 0 := div_ne_zero hb0 (sub_ne_zero.mpr hab.symm)
  have he (s : ℝ) : 1 - q * X s = Y s / c := by
    dsimp only [q, X, Y, c]
    field_simp [ha0, sub_ne_zero.mpr hab, sub_ne_zero.mpr hab.symm]
    ring
  have hD (s : ℝ) (hs : s ∈ uIcc 0 1) :
      HasDerivAt F (log (Y s) / X s) s := by
    rw [uIcc_of_le zero_le_one] at hs
    have hX := i4_scale_affine_pos ha hs
    have hY := i4_scale_affine_pos hb hs
    have hX' : HasDerivAt X (-a) s := by
      simpa only [X, mul_one] using ((hasDerivAt_id' s).const_mul a).const_sub 1
    have hQ : q * X s ≠ 1 := fun h =>
      (div_ne_zero hY.ne' hc) (by rw [← he, h, sub_self])
    have hD := ((i4_hasDerivAt_real_dilog hQ (mul_ne_zero hq hX.ne')).comp s
      (hX'.const_mul q))
    refine ((((hX'.log hX.ne').const_mul (-log c)).add hD).div_const a).congr_deriv ?_
    change ((-log c) * (-a / X s) + (-log (1 - q * X s) / (q * X s)) * (q * -a)) / a =
      log (Y s) / X s
    rw [he, log_div hY.ne' hc]
    field_simp [ha0, hq, hX.ne']
    ring
  have hI : IntervalIntegrable (fun s => log (Y s) / X s) volume 0 1 :=
    ((i4_continuousOn_scale_log hb).div (by fun_prop)
      (fun _ hs => (i4_scale_affine_pos ha hs).ne')).intervalIntegrable_of_Icc zero_le_one
  rw [← i4_scale_mixed_value ha hb, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hD hI]
  simp only [F, X, c, q, mul_one, mul_zero, sub_zero, log_one, zero_add]
  rw [← sub_div]

theorem i4_p2_outer_scale_mixed_diagonal {a : ℝ} (ha : a ≠ 0) :
    i4ScaleMixedValue a a = -log (1 - a) ^ 2 / (2 * a) := by
  have h : 0 < a * a := mul_self_pos.mpr ha
  simp only [i4ScaleMixedValue, i4ScaleMixedPrim, ite_eq_right ha, ite_eq_left h,
    mul_one, div_self ha, log_one, zero_mul, zero_add, sub_self, zero_div, dilogI_zero,
    add_zero, mul_zero, sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  field_simp [ha]
  ring

theorem i4_p2_outer_scale_log_sq_explicit {a : ℝ} (ha : a < 1) (ha0 : a ≠ 0) :
    i4ScaleSqValue a = 2 * i4Trilog a / a := by
  have hp : 1 / a < 0 ∨ 1 < 1 / a := by
    rcases lt_or_gt_of_ne ha0 with h | h
    · exact Or.inl (div_neg_of_pos_of_neg zero_lt_one h)
    · exact Or.inr ((lt_div_iff₀ h).mpr (by simpa only [one_mul] using ha))
  have hi : a⁻¹ < 0 ∨ 1 < a⁻¹ := by simpa only [one_div] using hp
  simp only [i4ScaleSqValue, i4LogSqPolePrim, ite_eq_right (inv_ne_zero ha0),
    ite_eq_left hi, log_one, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul,
    mul_zero, zero_add, one_div, inv_inv, zero_sub]
  ring

end QED.ThreeLoopE

end
