/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadUMappedCov
public import QED.Polylog.Deriv
import QED.ThreeLoopD.SetDMastersI12RHighSBadUMixed
import QED.ThreeLoopE.SetEMastersI4P2MElementary
import QED.Polylog.ParamHPL

/-!
# Set (d), master I₁₂: first and second coefficients of the bulk moment

Reflection makes the affine logarithm regular at both endpoints.
Its pure moments and the mixed dilogarithmic moment evaluate the first
and second Taylor coefficients.
-/

public section

open Real Set MeasureTheory

namespace QED.ThreeLoopD

open QED.Polylog QED.ThreeLoopE

private theorem i12HSBad_U_reflect (f : ℝ → ℝ) :
    (∫ t in Ioo (0 : ℝ) 1, f (1 - t)) = ∫ t in Ioo (0 : ℝ) 1, f t := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left, sub_self, sub_zero,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

private theorem i12HSBad_U_log_reflect (s t : ℝ) :
    i12HSBadUMobLog s (1 - t) = -log t - log (1 - s + s * t) := by
  unfold i12HSBadUMobLog
  rw [sub_sub_cancel, show 1 - s * (1 - t) = 1 - s + s * t by ring]

private theorem i12HSBad_U_affine_continuous {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (fun t => log (1 - s + s * t)) (Icc 0 1) := by
  apply ContinuousOn.log (by fun_prop)
  intro t ht
  have hp := mul_nonneg hs.1.le ht.1
  exact ne_of_gt (by linarith [hs.2])

private theorem i12HSBad_U_integral_one {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (∫ t in Ioo (0 : ℝ) 1, i12HSBadUMobLog s t) = 2 + (1 - s) / s * log (1 - s) := by
  have hL : IntegrableOn log (Ioo (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      intervalIntegral.intervalIntegrable_log'
  have hR : IntegrableOn (fun t => log (1 - s + s * t)) (Ioo (0 : ℝ) 1) :=
    (i12HSBad_U_affine_continuous hs).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← i12HSBad_U_reflect (i12HSBadUMobLog s)]
  simp only [i12HSBad_U_log_reflect]
  have hL' : IntegrableOn (fun t => -log t) (Ioo (0 : ℝ) 1) := hL.neg
  rw [integral_sub hL' hR, integral_neg, i4P2_integral_log_unit,
    i4P2_integral_log_affine hs.1 hs.2]
  ring

private theorem i12HSBad_U_integral_two {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (∫ t in Ioo (0 : ℝ) 1, i12HSBadUMobLog s t ^ 2 / 2) =
      4 + (1 - s) / s * (2 * log (1 - s) - log (1 - s) ^ 2 - Li₂ s) := by
  let a : ℝ → ℝ := log
  let b : ℝ → ℝ := fun t => log (1 - s + s * t)
  have hL : IntegrableOn (fun t => a t ^ 2) (Ioo (0 : ℝ) 1) := by
    simpa [a, sq_abs] using ParamHPL.integrableOn_abs_log_pow_Ioo 2
  have hR : IntegrableOn (fun t => b t ^ 2) (Ioo (0 : ℝ) 1) :=
    ((i12HSBad_U_affine_continuous hs).pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hM : IntegrableOn (fun t => a t * b t) (Ioo (0 : ℝ) 1) := by
    have hm : Measurable (fun t => a t * b t) := by unfold a b; fun_prop
    apply ((hL.add hR).const_mul (1 / 2)).mono' hm.aestronglyMeasurable
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun t _ => ?_
    rw [Real.norm_eq_abs, abs_mul]
    change |a t| * |b t| ≤ (1 / 2) * (a t ^ 2 + b t ^ 2)
    nlinarith [sq_nonneg (|a t| - |b t|), sq_abs (a t), sq_abs (b t)]
  rw [← i12HSBad_U_reflect (fun t => i12HSBadUMobLog s t ^ 2 / 2)]
  have he : ∀ t : ℝ, i12HSBadUMobLog s (1 - t) ^ 2 / 2 =
      (1 / 2) * a t ^ 2 + (1 / 2) * b t ^ 2 + a t * b t := by
    intro t
    rw [i12HSBad_U_log_reflect]
    unfold a b
    ring
  simp only [he]
  have hLR : IntegrableOn (fun t => (1 / 2) * a t ^ 2 + (1 / 2) * b t ^ 2) (Ioo 0 1) :=
    (hL.const_mul _).add (hR.const_mul _)
  rw [integral_add hLR hM,
    integral_add (hL.const_mul _) (hR.const_mul _), integral_const_mul, integral_const_mul]
  unfold a b
  rw [i4P2_integral_log_sq_unit, i4P2_integral_log_sq_affine hs.1 hs.2,
    i12HSBad_integral_log_affine_mul hs]
  ring

private theorem i12HSBad_UMobArg_mem {w : ℝ} (hw : 0 < w) :
    i12HSBadUMobArg w ∈ Ioo (0 : ℝ) 1 := by
  have hp : 0 < w / (1 + w) := by positivity
  have hl : w / (1 + w) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  exact ⟨sq_pos_of_pos hp, by unfold i12HSBadUMobArg; nlinarith⟩

/-- First coefficient of the regular bulk moment. -/
theorem i12HSU_one_eq_mobius_closed {w : ℝ} (hw : 0 < w) :
    let s := i12HSBadUMobArg w
    i12HSU 1 w = ((1 + w) ^ 2)⁻¹ * (2 + (1 - s) / s * log (1 - s)) := by
  dsimp only
  rw [i12HSU_eq_mobius 1 hw.le]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  rw [i12HSBad_U_integral_one (i12HSBad_UMobArg_mem hw)]

/-- Second coefficient of the regular bulk moment. -/
theorem i12HSU_two_eq_mobius_closed {w : ℝ} (hw : 0 < w) :
    let s := i12HSBadUMobArg w
    i12HSU 2 w = ((1 + w) ^ 2)⁻¹ *
      (4 + (1 - s) / s * (2 * log (1 - s) - log (1 - s) ^ 2 - Li₂ s)) := by
  dsimp only
  rw [i12HSU_eq_mobius 2 hw.le]
  norm_num only [Nat.factorial_two, Nat.cast_ofNat]
  rw [i12HSBad_U_integral_two (i12HSBad_UMobArg_mem hw)]

end QED.ThreeLoopD
