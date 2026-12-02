/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPLSeries
import QED.Polylog.HPLLowWeight
import QED.ThreeLoopD.SetDMastersI9MThreeOuter
import QED.Polylog.ExtraIntegrals

/-!
# Endpoint estimates for the mixed-moment antiderivatives

The power series of a word without a trailing zero bounds the
remainder of its linear Taylor polynomial. This controls a simple
pole times arbitrary powers of the logarithm at zero. At one the
regular logarithm decays faster than any power of the singular one.
-/

public section

open Set Real Filter Topology QED.Polylog QED.Polylog.HPL
open QED.Polylog.HPL.Letter

namespace QED.ThreeLoopD

private theorem i2P2Ul_coef_zero {w : List Letter} (hne : w ≠ []) : coef w 0 = 0 := by
  cases w with
  | nil => exact False.elim (hne rfl)
  | cons a w => exact coef_cons_zero a w

/-- Uniform quadratic remainder after the linear term for a word without a trailing zero. -/
theorem abs_i2P2Ul_hpl_linear_remainder {w : List Letter} (hne : w ≠ [])
    (hw : w.getLast? ≠ some zero) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (1/2)) :
    |hpl w t - coef w 1 * t| ≤ 2 * t^2 := by
  have ht1 : t < 1 := ht.2.trans_lt (by norm_num)
  have ht0 := ht.1
  let f (n : ℕ) := coef w n * t^n
  have hs : HasSum f (hpl w t) := hasSum_coef_mul_pow w hw ⟨ht0, ht1⟩
  have h := hs.summable.sum_add_tsum_nat_add 2
  rw [hs.tsum_eq] at h
  have hsplit : hpl w t - coef w 1 * t = ∑' n : ℕ, f (n+2) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [f, i2P2Ul_coef_zero hne, pow_one, pow_zero, zero_mul, zero_add] at h
    simpa only [add_sub_cancel_left] using (congrArg (· - coef w 1 * t) h).symm
  have hg : Summable (fun n : ℕ => t^n) :=
    summable_geometric_of_lt_one ht0.le ht1
  have hg' := (summable_nat_add_iff 2).2 hg
  have hn : ∀ n : ℕ, ‖f (n+2)‖ ≤ t^(n+2) := by
    intro n
    simp only [f, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos ht0]
    exact mul_le_of_le_one_left (by positivity) (abs_coef_le_one w _)
  have hsf : Summable fun n : ℕ => ‖f (n+2)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hn hg'
  rw [hsplit, ← Real.norm_eq_abs]
  calc
    _ ≤ ∑' n : ℕ, ‖f (n+2)‖ := norm_tsum_le_tsum_norm hsf
    _ ≤ ∑' n : ℕ, t^(n+2) := hsf.tsum_le_tsum hn hg'
    _ = t^2 / (1 - t) := by
      simp only [pow_add, tsum_mul_right, tsum_geometric_of_lt_one ht0.le ht1, div_eq_mul_inv,
        mul_comm]
    _ ≤ _ := by
      rw [div_le_iff₀ (sub_pos.mpr ht1)]
      nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1 - 2*t by linarith [ht.2])]

/-- Logarithms multiplying the remainder after dividing the Taylor expansion by `t`. -/
theorem tendsto_i2P2Ul_log_pow_mul_hpl_linear {w : List Letter} (hne : w ≠ [])
    (hw : w.getLast? ≠ some zero) (n : ℕ) :
    Tendsto (fun t => log t^n * (hpl w t * t⁻¹ - coef w 1)) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_i9M3_log_pow_mul_rpow_zero n (r := 1) one_pos).abs.const_mul 2
  simp only [rpow_one, abs_zero, mul_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1/2)] with t ht
  have hr := abs_i2P2Ul_hpl_linear_remainder hne hw ht
  have he : |hpl w t * t⁻¹ - coef w 1| ≤ 2*t := by
    rw [← div_eq_mul_inv,
      show hpl w t / t - coef w 1 = (hpl w t - coef w 1 * t) / t by
        field_simp [ht.1.ne'], abs_div, abs_of_pos ht.1, div_le_iff₀ ht.1]
    convert hr using 1
    ring
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos ht.1]
  calc _ ≤ |log t ^ n| * (2*t) := mul_le_mul_of_nonneg_left he (abs_nonneg _)
       _ = _ := by ring

/-- The ratio of a harmonic polylogarithm to its argument tends to its linear coefficient. -/
theorem tendsto_i2P2Ul_hpl_linear {w : List Letter} (hne : w ≠ [])
    (hw : w.getLast? ≠ some zero) :
    Tendsto (fun t => hpl w t * t⁻¹) (𝓝[>] 0) (𝓝 (coef w 1)) := by
  have h := (tendsto_i2P2Ul_log_pow_mul_hpl_linear hne hw 0).add_const (coef w 1)
  simpa only [pow_zero, one_mul, sub_add_cancel, zero_add] using h

/-- The regular logarithm at one dominates an arbitrary power of the singular logarithm. -/
theorem tendsto_i2P2Ul_H1_pow_mul_log (n : ℕ) :
    Tendsto (fun t => hpl [one] t ^ n * log t) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := abs_log_pow_le n (δ := 1/2) (by norm_num)
  have hz : Tendsto (fun t : ℝ => (1-t) ^ (1/2 : ℝ)) (𝓝[<] 1) (𝓝 0) :=
    (tendsto_rpow_nhdsGT_zero (by norm_num)).comp tendsto_one_sub_nhdsLT_one
  have hb := hz.const_mul (2 * C)
  rw [mul_zero] at hb
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [Ico_mem_nhdsLT (by norm_num : (1/2 : ℝ) < 1)] with t ht
  have ht0 : 0 < t := by linarith [ht.1]
  have ht1 := sub_pos.mpr ht.2
  have hv := one_sub_inv_le_log_of_pos ht0
  have he : t⁻¹ - 1 = (1-t)/t := by field_simp [ht0.ne']
  have hl : |log t| ≤ 2 * (1-t) := by
    rw [abs_of_nonpos (log_nonpos ht0.le ht.2.le)]
    calc _ ≤ (1-t)/t := by rw [← he]; linarith
         _ ≤ (1-t)/(1/2) := div_le_div_of_nonneg_left ht1.le (by norm_num) ht.1
         _ = _ := by ring
  rw [Real.norm_eq_abs, abs_mul, abs_pow, hpl_one ⟨ht0, ht.2⟩, abs_neg]
  calc
    _ ≤ (C * (1-t) ^ (-(1/2) : ℝ)) * (2 * (1-t)) :=
      mul_le_mul (h _ ⟨ht1, sub_le_self 1 ht0.le⟩) hl (abs_nonneg _) (by positivity)
    _ = (2*C) * ((1-t) ^ (-(1/2) : ℝ) * (1-t)) := by ring
    _ = _ := by
      have hh : (1-t) ^ (-(1/2) : ℝ) * (1-t) = (1-t) ^ (1/2 : ℝ) := by
        calc
          _ = (1-t) ^ (-(1/2) : ℝ) * (1-t) ^ (1 : ℝ) := by rw [rpow_one]
          _ = _ := by rw [← rpow_add ht1]; norm_num
      rw [hh]

end QED.ThreeLoopD
