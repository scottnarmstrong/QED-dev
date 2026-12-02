/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2AngWeightSq

/-!
# Squared angular-weight logarithm in the complex angular denominator

The even weight allows reflection in the angular variable. Its integral is
then the real resolvent moment at `b = (1 + k²) / (1 - k²)`.
-/

public section

open MeasureTheory Set Real QED.Polylog

namespace QED.ThreeLoopD

private theorem i5C2_angular_even {k : ℝ} (hk : k ^ 2 < 1) {f : ℝ → ℝ} (hf : Continuous f)
    (he : ∀ z, f (-z) = f z) :
    (∫ z in Ioo (-1 : ℝ) 1, (f z : ℂ) / i5Dk k z) =
      ((∫ z in Ioo (-1 : ℝ) 1,
        f z * ((1 - k ^ 2) / ((1 - k ^ 2) ^ 2 + (2 * k) ^ 2 * z ^ 2)) : ℝ) : ℂ) := by
  let F : ℝ → ℂ := fun z => (f z : ℂ) / i5Dk k z
  have hc : Continuous F := Continuous.div (Complex.continuous_ofReal.comp hf)
    (by unfold i5Dk; fun_prop) (i5Dk_ne_zero hk)
  change (∫ z in Ioo (-1 : ℝ) 1, F z) = _
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
  have href : (∫ z in (-1 : ℝ)..1, F (-z)) = ∫ z in (-1 : ℝ)..1, F z := by
    rw [intervalIntegral.integral_comp_neg]
    norm_num
  let R : ℝ → ℝ := fun z => f z * ((1 - k ^ 2) / ((1 - k ^ 2) ^ 2 + (2 * k) ^ 2 * z ^ 2))
  change (∫ z in (-1 : ℝ)..1, F z) = ((∫ z in Ioo (-1 : ℝ) 1, R z : ℝ) : ℂ)
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [two_mul]
  nth_rw 2 [← href]
  have hn : IntervalIntegrable (fun z => F (-z)) volume (-1) 1 :=
    (hc.comp continuous_neg).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add (hc.intervalIntegrable _ _) hn]
  rw [intervalIntegral.integral_congr (g := fun z => ((2 * R z : ℝ) : ℂ)) (fun z _ => by
        unfold F R
        rw [he]
        exact i5_angLogW_even hk _),
    intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  push_cast
  ring

private theorem i5C2_angular_weight_sq_continuous :
    Continuous fun z : ℝ => √(1 - z ^ 2) * log (1 - z ^ 2) ^ 2 := by
  have e (u : ℝ) : √u * log u ^ 2 = 16 * (√(√u) * log (√(√u))) ^ 2 := by
    rcases le_or_gt 0 u with hu | hu
    · rw [log_sqrt (sqrt_nonneg u), log_sqrt hu, mul_pow, sq_sqrt (sqrt_nonneg u)]
      ring
    · rw [sqrt_eq_zero_of_nonpos hu.le, sqrt_zero]
      ring
  simp_rw [e]
  exact ((continuous_mul_log.comp (by fun_prop :
    Continuous fun z : ℝ => √(√(1 - z ^ 2)))).pow 2).const_mul 16

/-- The normalized second angular moment of the angular-weight logarithm. -/
@[expose] noncomputable def i5C2AngularW2 (k : ℝ) : ℝ :=
  4 * log 2 ^ 2 + π ^ 2 / 3 + 2 * (1 + k ^ 2) / k ^ 2 *
    (Li₂ (-k ^ 2) + log (1 + k ^ 2) ^ 2 - 2 * log 2 * log (1 + k ^ 2))

/-- The angular integral of the squared angular-weight logarithm. -/
theorem integral_i5C2_angular_weight_sq {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) :
    (∫ z in Ioo (-1 : ℝ) 1, ((√(1 - z ^ 2) * log (1 - z ^ 2) ^ 2 : ℝ) : ℂ) / i5Dk k z) =
      ((π / 2 * i5C2AngularW2 k : ℝ) : ℂ) := by
  have hk0 := hk.1
  have hk2 : k ^ 2 < 1 := by nlinarith [hk.2]
  have hD : 0 < 1 - k ^ 2 := sub_pos.mpr hk2
  set b := (1 + k ^ 2) / (1 - k ^ 2) with hb
  have hb1 : 1 < b := (one_lt_div hD).2 (by nlinarith [sq_pos_of_pos hk0])
  rw [i5C2_angular_even hk2 i5C2_angular_weight_sq_continuous
    (by intro z; simp only [neg_sq])]
  congr 1
  have e (z : ℝ) : √(1 - z ^ 2) * log (1 - z ^ 2) ^ 2 *
      ((1 - k ^ 2) / ((1 - k ^ 2) ^ 2 + (2 * k) ^ 2 * z ^ 2)) =
      (1 / (1 - k ^ 2)) *
        (√(1 - z ^ 2) * log (1 - z ^ 2) ^ 2 / i5C2ResolventDen b z) := by
    have eD : (1 - k ^ 2) ^ 2 + (2 * k) ^ 2 * z ^ 2 =
        (1 - k ^ 2) ^ 2 * i5C2ResolventDen b z := by
      unfold i5C2ResolventDen
      rw [hb]
      field_simp
      ring
    rw [eD]
    have hpos : 0 < (1 - k ^ 2) ^ 2 + (2 * k) ^ 2 * z ^ 2 := by positivity
    rw [eD] at hpos
    have hden : i5C2ResolventDen b z ≠ 0 := (right_ne_zero_of_mul hpos.ne')
    field_simp
  simp_rw [e, integral_const_mul]
  change 1 / (1 - k ^ 2) * i5C2LogWeight b 2 = _
  rw [i5C2_log_weight_two hb1]
  have hB : 0 < 1 + k ^ 2 := by positivity
  have e₁ : (b - 1) / (b + 1) = k ^ 2 := by
    rw [hb]
    field_simp
    ring
  have e₂ : 1 + 1 / b = 2 / (1 + k ^ 2) := by
    rw [hb]
    field_simp
    ring
  rw [e₁, e₂, log_div (by norm_num) hB.ne', hb]
  unfold i5C2AngularW2
  field_simp [hk0.ne', hD.ne', hB.ne']
  ring_nf
  field_simp [hk0.ne']
  ring

end QED.ThreeLoopD
