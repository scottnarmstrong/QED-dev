/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2ScaleTrilog
import QED.ThreeLoopE.SetEMastersI10KabVal
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Set (e), master I₄: the normalized squared-log primitive at one

The two branches of the squared-log primitive use reciprocal arguments.
Both have the same finite limit at one because the logarithmic divergence
is multiplied by a squared logarithm vanishing there.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology QED.Polylog
open QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

private theorem i4_tendsto_log_one_left :
    Tendsto log (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  simpa only [log_one] using (continuousAt_log one_ne_zero).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))

private theorem i4_tendsto_dilog_one_left :
    Tendsto dilogI (𝓝[<] (1 : ℝ)) (𝓝 (π ^ 2 / 6)) := by
  refine tendsto_Li₂_one_left.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (s := Iio (1 : ℝ)) (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1))]
    with x h₁ h₀
  exact (dilogI_eq_Li₂ ⟨h₀, h₁⟩).symm

private theorem i4_tendsto_sq_log_mul_log_complement :
    Tendsto (fun x : ℝ => log x ^ 2 * log (1 - x)) (𝓝[<] 1) (𝓝 0) := by
  have hx : Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun x : ℝ => 1 - x) (𝓝[<] 1) (𝓝 0) := by
    simpa only [sub_self] using
      ((by fun_prop : Continuous fun x : ℝ => 1 - x).tendsto 1).mono_left nhdsWithin_le_nhds
  have ht := (Real.continuous_mul_log.tendsto 0).comp hu
  simp only [zero_mul] at ht
  have hh := i10_tendsto_xlogx_log_one_sub.sub ht
  have hh' : Tendsto (fun x : ℝ => x * log x * log (1 - x)) (𝓝[<] 1) (𝓝 0) := by
    rw [sub_zero] at hh
    exact hh.congr fun x => by simp only [Function.comp_apply]; ring
  have h := (hh'.mul i4_tendsto_log_one_left).div hx one_ne_zero
  have h₀ : Tendsto (fun x : ℝ => (x * log x * log (1 - x)) * log x / x)
      (𝓝[<] 1) (𝓝 0) := by simpa only [Pi.div_def, mul_zero, zero_div] using h
  refine h₀.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (s := Iio (1 : ℝ)) (Ioi_mem_nhds zero_lt_one)]
    with x hx
  have hne : x ≠ 0 := (mem_Ioi.mp hx).ne'
  field_simp

theorem i4_tendsto_log_sq_pole_prim_one_left :
    Tendsto (i4LogSqPolePrim 1) (𝓝[<] 1) (𝓝 (-2 * zeta3)) := by
  have h := (i4_tendsto_sq_log_mul_log_complement.add
    ((i4_tendsto_log_one_left.mul i4_tendsto_dilog_one_left).const_mul 2)).sub
      (i4_tendsto_trilog_one.const_mul 2)
  simp only [zero_mul, mul_zero, add_zero, zero_sub] at h
  rw [show -(2 * zeta3) = -2 * zeta3 by ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hlt : x < 1 := hx
  simp [i4LogSqPolePrim, hlt]
  ring

theorem i4_tendsto_log_sq_pole_prim_one_right :
    Tendsto (i4LogSqPolePrim 1) (𝓝[>] 1) (𝓝 (-2 * zeta3)) := by
  have hInv : Tendsto (fun x : ℝ => x⁻¹) (𝓝[>] 1) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa only [inv_one] using
        (continuousAt_inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (inv_lt_one₀ (zero_lt_one.trans (mem_Ioi.mp hx))).2 hx
  have hL : Tendsto log (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    simpa only [log_one] using (continuousAt_log one_ne_zero).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
  have h := (((hL.pow 3).div_const 3).add
      (i4_tendsto_sq_log_mul_log_complement.comp hInv)).sub
    ((hL.mul (i4_tendsto_dilog_one_left.comp hInv)).const_mul 2) |>.sub
      ((i4_tendsto_trilog_one.comp hInv).const_mul 2)
  have he : Tendsto (fun x : ℝ => log x ^ 3 / 3 +
      log x⁻¹ ^ 2 * log (1 - x⁻¹) - 2 * (log x * dilogI x⁻¹) - 2 * i4Trilog x⁻¹)
      (𝓝[>] 1) (𝓝 (-2 * zeta3)) := by
    simpa only [Function.comp_apply, zero_pow (by decide : (3 : ℕ) ≠ 0), zero_div,
      mul_zero, zero_mul, add_zero, sub_zero, zero_sub, neg_mul] using h
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hgt : 1 < x := hx
  have hnot : ¬x < 1 := not_lt.mpr hgt.le
  simp only [i4LogSqPolePrim, one_ne_zero, ite_false, not_lt.mpr zero_le_one,
    hnot, or_false, one_div, log_inv, neg_sq]
  ring

end QED.ThreeLoopE

end
