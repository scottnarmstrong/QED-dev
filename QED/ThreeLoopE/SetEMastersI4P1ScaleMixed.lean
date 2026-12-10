/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1ScaleBasic
import QED.ThreeLoopE.SetEMastersI4P2MElementary

/-!
# Set (e), master I₄: a logarithm over a linear scale factor

Two dilogarithm arguments cover the cases of equal or opposite signs of the
affine coefficients. Their complements are positive throughout the closed unit
interval. The formula includes zero and coincident coefficients.
-/

@[expose] public section

open MeasureTheory Set Real
open QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

/-- A primitive of `log (1 - b * s) / (1 - a * s)` for `a ≠ 0`. -/
noncomputable def i4ScaleMixedPrim (a b s : ℝ) : ℝ :=
  let X := 1 - a * s
  if 0 < a * b then
    -(log (b / a) * log X + log X ^ 2 / 2 + dilogI ((b - a) / (b * X))) / a
  else (-log ((a - b) / a) * log X + dilogI (b * X / (b - a))) / a

/-- The definite mixed scale integral. -/
noncomputable def i4ScaleMixedValue (a b : ℝ) : ℝ :=
  if a = 0 then
    if b = 0 then 0 else -1 - (1 - b) * log (1 - b) / b
  else i4ScaleMixedPrim a b 1 - i4ScaleMixedPrim a b 0

private theorem i4_scale_same_sign {a b s : ℝ} (ha : a < 1) (hb : b < 1)
    (hs : s ∈ Icc 0 1) (hab : 0 < a * b) :
    HasDerivAt (i4ScaleMixedPrim a b) (log (1 - b * s) / (1 - a * s)) s := by
  let X := 1 - a * s
  let Y := 1 - b * s
  have hX : 0 < X := i4_scale_affine_pos ha hs
  have hY : 0 < Y := i4_scale_affine_pos hb hs
  have ha0 : a ≠ 0 := fun h => by simp [h] at hab
  have hb0 : b ≠ 0 := fun h => by simp [h] at hab
  have hAB : 0 < a / b := div_pos_iff.mpr (mul_pos_iff.mp hab)
  have hlog := i4_hasDerivAt_scale_log hX
  have hX' : HasDerivAt (fun s => 1 - a * s) (-a) s :=
    ((hasDerivAt_id' s).const_mul a).const_sub 1 |>.congr_deriv (by simp)
  have he : 1 - (b - a) / (b * X) = a / b * (Y / X) := by
    have hX0 : 1 - a * s ≠ 0 := hX.ne'
    dsimp [X, Y]
    field_simp [hX0]
    ring
  have hq : (b - a) / (b * X) < 1 :=
    sub_pos.mp (he ▸ mul_pos hAB (div_pos hY hX))
  have hdQ : HasDerivAt (fun s => (b - a) / (b * (1 - a * s)))
      ((a / X) * ((b - a) / (b * X))) s := by
    have := (hasDerivAt_const s (b - a)).div (hX'.const_mul b) (mul_ne_zero hb0 hX.ne')
    refine this.congr_deriv ?_
    change (0 * (b * X) - (b - a) * (b * -a)) / (b * X) ^ 2 = _
    field_simp
    ring
  have hdL : HasDerivAt (fun s => dilogI ((b - a) / (b * (1 - a * s))))
      (-(a / X) * log (1 - (b - a) / (b * X))) s := by
    by_cases h : a = b
    · subst b
      simpa using hasDerivAt_const s (dilogI 0)
    · have hq0 : (b - a) / (b * X) ≠ 0 :=
        div_ne_zero (sub_ne_zero.mpr (Ne.symm h)) (mul_ne_zero hb0 hX.ne')
      refine ((hasDerivAt_dilogI_of_ne hq hq0).comp s hdQ).congr_deriv ?_
      field_simp
  have hbase := (hlog.const_mul (log (b / a))).add ((hlog.pow 2).div_const 2)
  have hd := (hbase.add hdL).neg.div_const a
  have hLog : log (1 - (b - a) / (b * X)) = log (a / b) + (log Y - log X) := by
    rw [he, log_mul hAB.ne' (div_pos hY hX).ne', log_div hY.ne' hX.ne']
  have hCancel : log (b / a) + log (a / b) = 0 := by
    rw [log_div hb0 ha0, log_div ha0 hb0]
    ring
  have hd' := hd.congr_deriv (show _ = log Y / X from by
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    change -(log (b / a) * (-a / X) + 2 * log X * (-a / X) / 2 +
      -(a / X) * log (1 - (b - a) / (b * X))) / a = _
    rw [hLog]
    field_simp
    linear_combination hCancel)
  refine hd'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  simp [i4ScaleMixedPrim, hab]

private theorem i4_scale_opposite_sign {a b s : ℝ} (ha : a < 1) (hb : b < 1)
    (hs : s ∈ Icc 0 1) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : ¬0 < a * b) :
    HasDerivAt (i4ScaleMixedPrim a b) (log (1 - b * s) / (1 - a * s)) s := by
  let X := 1 - a * s
  let Y := 1 - b * s
  have hX : 0 < X := i4_scale_affine_pos ha hs
  have hY : 0 < Y := i4_scale_affine_pos hb hs
  have hC : 0 < (a - b) / a := by
    rw [div_pos_iff]
    rcases lt_or_gt_of_ne ha0 with h | h
    · exact Or.inr ⟨sub_neg.mpr (by nlinarith only [h, le_of_not_gt hab]), h⟩
    · exact Or.inl ⟨sub_pos.mpr (by nlinarith only [h, le_of_not_gt hab]), h⟩
  have hC' : 0 < a / (a - b) := by
    rw [← inv_div]; exact inv_pos.mpr hC
  have hab0 : b - a ≠ 0 := by
    intro h
    have e : b = a := sub_eq_zero.mp h
    exact hab (by rw [e]; exact mul_self_pos.mpr ha0)
  have hlog := i4_hasDerivAt_scale_log hX
  have hX' : HasDerivAt (fun s => 1 - a * s) (-a) s :=
    ((hasDerivAt_id' s).const_mul a).const_sub 1 |>.congr_deriv (by simp)
  have he : 1 - b * X / (b - a) = a / (a - b) * Y := by
    have hba0 := sub_ne_zero.mpr (sub_ne_zero.mp hab0).symm
    have hX0 : 1 - a * s ≠ 0 := hX.ne'
    dsimp [X, Y]
    field_simp [hX0]
    ring
  have hq : b * X / (b - a) < 1 := sub_pos.mp (he ▸ mul_pos hC' hY)
  have hq0 : b * X / (b - a) ≠ 0 := div_ne_zero (mul_ne_zero hb0 hX.ne') hab0
  have hdQ : HasDerivAt (fun s => b * (1 - a * s) / (b - a))
      (-b * a / (b - a)) s := by
    convert (hX'.const_mul b).div_const (b - a) using 1
    ring
  have hdL := (hasDerivAt_dilogI_of_ne hq hq0).comp s hdQ
  have hd := ((hlog.const_mul (-log ((a - b) / a))).add hdL).div_const a
  have hLog : log (1 - b * X / (b - a)) = log (a / (a - b)) + log Y := by
    rw [he, log_mul hC'.ne' hY.ne']
  have hCancel : log ((a - b) / a) + log (a / (a - b)) = 0 := by
    rw [← inv_div a (a - b), log_inv]
    ring
  have hd' := hd.congr_deriv (show _ = log Y / X from by
    change (-log ((a - b) / a) * (-a / X) +
      (-log (1 - b * X / (b - a)) / (b * X / (b - a))) * (-b * a / (b - a))) / a = _
    rw [hLog, show log (a / (a - b)) = -log ((a - b) / a) by linarith]
    field_simp
    ring)
  refine hd'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  simp [i4ScaleMixedPrim, hab, Function.comp_def]

private theorem i4_hasDerivAt_scale_mixed {a b s : ℝ} (ha : a < 1) (hb : b < 1)
    (hs : s ∈ Icc 0 1) (ha0 : a ≠ 0) :
    HasDerivAt (i4ScaleMixedPrim a b) (log (1 - b * s) / (1 - a * s)) s := by
  by_cases hb0 : b = 0
  · subst b
    have hzero : i4ScaleMixedPrim a 0 = fun _ => 0 := by
      funext t
      simp [i4ScaleMixedPrim, ha0]
    simpa only [hzero, zero_mul, sub_zero, log_one, zero_div] using hasDerivAt_const s (0 : ℝ)
  by_cases hab : 0 < a * b
  · exact i4_scale_same_sign ha hb hs hab
  · exact i4_scale_opposite_sign ha hb hs ha0 hb0 hab

theorem i4_scale_mixed_value {a b : ℝ} (ha : a < 1) (hb : b < 1) :
    (∫ s in Ioo (0 : ℝ) 1, log (1 - b * s) / (1 - a * s)) =
      i4ScaleMixedValue a b := by
  by_cases ha0 : a = 0
  · subst a
    by_cases hb0 : b = 0
    · subst b
      simp [i4ScaleMixedValue]
    have hd : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s => i4P2LogPrim (1 - b * s) / (-b)) (log (1 - b * s)) s := by
      intro s hs
      have h := (hasDerivAt_i4P2LogPrim (i4_scale_affine_pos hb hs)).comp s
        (((hasDerivAt_id' s).const_mul b).const_sub 1)
      refine (h.div_const (-b)).congr_deriv ?_
      simpa only [mul_one] using mul_div_cancel_right₀ (log (1 - b * s)) (neg_ne_zero.mpr hb0)
    simp only [zero_mul, sub_zero, div_one, i4ScaleMixedValue, ite_true, ite_eq_right hb0]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
        (fun s hs => hd s (Ioo_subset_Icc_self hs))
        ((i4_continuousOn_scale_log hb).intervalIntegrable_of_Icc zero_le_one)]
    simp only [mul_zero, mul_one, sub_zero, i4P2LogPrim, log_one, zero_sub, one_mul]
    field_simp
    ring
  · have hc : ContinuousOn (fun s => log (1 - b * s) / (1 - a * s)) (Icc 0 1) := by
      exact (i4_continuousOn_scale_log hb).div (by fun_prop)
        (fun s hs => (i4_scale_affine_pos ha hs).ne')
    have hd := fun s hs => i4_hasDerivAt_scale_mixed ha hb (s := s) hs ha0
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
        (fun s hs => hd s (Ioo_subset_Icc_self hs))
        (hc.intervalIntegrable_of_Icc zero_le_one), i4ScaleMixedValue, ite_eq_right ha0]

end QED.ThreeLoopE

end
