/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# The angular logarithm in the mixed moment of master I₂

After reversing the photon line parameters, θ is the fractional position
on their slice. The logarithm of the sum of the lines is
`log (s / (θ (1 - θ)))`. Integrating it over the clipped slice replaces
the two bounds by two capped integrals from zero and one full integral.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open scoped Interval

namespace QED.ThreeLoopD

/-- A primitive of `log (s / (θ (1 - θ)))` vanishing at zero. -/
noncomputable def i2P2UlThetaPrim (s θ : ℝ) : ℝ :=
  θ * log s - θ * log θ + (1 - θ) * log (1 - θ) + 2 * θ

private theorem i2P2UlThetaPrim_continuous (s : ℝ) :
    Continuous (i2P2UlThetaPrim s) := by
  unfold i2P2UlThetaPrim
  exact ((continuous_id.mul continuous_const).sub continuous_mul_log).add
    (continuous_mul_log.comp (continuous_const.sub continuous_id)) |>.add
      (continuous_const.mul continuous_id)

private theorem i2P2UlThetaPrim_deriv {s θ : ℝ} (hs : 0 < s) (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (i2P2UlThetaPrim s) (log (s / (θ * (1 - θ)))) θ := by
  have ht := hθ.1.ne'
  have hu := (sub_pos.mpr hθ.2).ne'
  have h := (hasDerivAt_mul_log hu).comp θ ((hasDerivAt_id θ).const_sub 1)
  unfold i2P2UlThetaPrim
  refine ((((hasDerivAt_id θ).mul_const (log s)).sub (hasDerivAt_mul_log ht)).add h).add
    ((hasDerivAt_id θ).const_mul 2) |>.congr_deriv ?_
  rw [log_div hs.ne' (mul_ne_zero ht hu), log_mul ht hu]
  ring

private theorem integral_i2P2UlThetaPrim {s a b : ℝ} (hs : 0 < s)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    (∫ θ in Ioo a b, log (s / (θ * (1 - θ)))) =
      i2P2UlThetaPrim s b - i2P2UlThetaPrim s a := by
  have hi : IntervalIntegrable (fun θ : ℝ => log (1 - θ)) volume a b := by
    have h := (intervalIntegral.intervalIntegrable_log' (a := 1 - a) (b := 1 - b)).comp_sub_left 1
    rwa [sub_sub_cancel, sub_sub_cancel] at h
  have hI : IntervalIntegrable (fun θ : ℝ => log (s / (θ * (1 - θ)))) volume a b := by
    have hbase := (intervalIntegrable_const (c := log s)).sub
      ((intervalIntegral.intervalIntegrable_log' (a := a) (b := b)).add hi)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le] at hbase ⊢
    refine hbase.congr_fun (fun θ hθ => ?_) measurableSet_Ioo
    have ht := (ha.trans_lt hθ.1).ne'
    have h1 := (sub_pos.mpr (hθ.2.trans_le hb)).ne'
    change _ = log (s / (θ * (1 - θ)))
    rw [log_div hs.ne' (mul_ne_zero ht h1), log_mul ht h1]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab
    (fun θ hθ => i2P2UlThetaPrim_deriv hs ⟨ha.trans_lt hθ.1, hθ.2.trans_le hb⟩) hI
    (((i2P2UlThetaPrim_continuous s).continuousAt (x := a)).continuousWithinAt.tendsto)
    (((i2P2UlThetaPrim_continuous s).continuousAt (x := b)).continuousWithinAt.tendsto)

private theorem i2P2UlThetaPrim_reflect (s θ : ℝ) :
    i2P2UlThetaPrim s (1 - θ) = i2P2UlThetaPrim s 1 - i2P2UlThetaPrim s θ := by
  simp only [i2P2UlThetaPrim, sub_sub_cancel, one_mul, log_one, sub_zero, mul_zero]
  ring

/-- The angular logarithm integral over the slice of the reciprocal photon-line rectangle. -/
theorem integral_i2P2Ul_theta {A B s : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hs : A * B / (A + B) < s) :
    (∫ θ in Ioo (max 0 (1 - s / B)) (min 1 (s / A)), log (s / (θ * (1 - θ)))) =
      i2P2UlThetaPrim s (min 1 (s / A)) + i2P2UlThetaPrim s (min 1 (s / B)) -
        i2P2UlThetaPrim s 1 := by
  have hs0 := (by positivity : 0 < A * B / (A + B)).trans hs
  have hsum : 1 < s / A + s / B := by
    have hl := (div_lt_iff₀ (add_pos hA hB)).mp hs
    have he : s / A + s / B = s * (A + B) / (A * B) := by
      field_simp
      ring
    rw [he, one_lt_div (mul_pos hA hB)]
    exact hl
  have hi : max 0 (1 - s / B) < min 1 (s / A) := by
    rw [lt_min_iff, max_lt_iff, max_lt_iff]
    refine ⟨⟨zero_lt_one, ?_⟩, ⟨div_pos hs0 hA, ?_⟩⟩
    · linarith [div_pos hs0 hB]
    · linarith
  have he : max 0 (1 - s / B) = 1 - min 1 (s / B) := by
    rcases le_total (s / B) 1 with h | h
    · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
    · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), sub_self]
  rw [integral_i2P2UlThetaPrim hs0 (le_max_left _ _) hi (min_le_left _ _),
    he, i2P2UlThetaPrim_reflect]
  ring

end QED.ThreeLoopD
