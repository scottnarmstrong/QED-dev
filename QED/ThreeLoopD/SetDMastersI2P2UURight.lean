/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UUPrimitive
import QED.Polylog.HPLRegular
import QED.Polylog.HPLValues5
import QED.Polylog.HPLValues4
import QED.Polylog.ExtraIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Upper endpoint of the squared log-𝒰 antiderivative

Harmonic polylogarithms starting with zero approach their values at
one at a rate that dominates any fixed power of the logarithm.
Subtracting the endpoint values in the coefficients of the powers of
(H(1)) cancels all remaining singular terms.
-/

public section

open Real Set Filter Topology MeasureTheory QED.Polylog QED.Polylog.HPL
open QED.Polylog.HPL.Letter
open scoped Interval

namespace QED.ThreeLoopD

private theorem i2P2UU_hpl_one_sub_bound {w : List Letter} (hw : ¬AllZero (zero :: w)) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ Ico (1 / 2 : ℝ) 1,
      |hpl (zero :: w) x - hpl (zero :: w) 1| ≤ C * (1 - x) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, h⟩ := abs_hpl_le_one_sub_rpow w (ε := 1 / 2) (by norm_num)
  refine ⟨4 * C, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith [hx.1]
  have hA := intervalIntegrable_kernel_mul_hpl_one (a := zero) (by decide) hw
  have hxA := intervalIntegrable_kernel_mul_hpl hw hx0.le hx.2
  have hi := hxA.symm.trans hA
  have hv : hpl (zero :: w) 1 - hpl (zero :: w) x =
      ∫ s in x..1, s⁻¹ * hpl w s := by
    simp only [hpl_cons_of_not_allZero hw]
    rw [← intervalIntegral.integral_add_adjacent_intervals hxA hi, add_sub_cancel_left]
    simp only [kernel_zero]
  have hP : IntervalIntegrable (fun s : ℝ => (1 - s) ^ (-(1 / 2) : ℝ)) volume x 1 := by
    have hh := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 - x)
      (by norm_num : -(1 / 2 : ℝ) > -1)).comp_sub_left 1).symm
    simpa only [sub_sub_cancel, sub_zero] using hh
  have hV : (∫ s in x..(1 : ℝ), (1 - s) ^ (-(1 / 2) : ℝ)) =
      2 * (1 - x) ^ (1 / 2 : ℝ) := by
    rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ => s ^ (-(1 / 2) : ℝ)) 1,
      sub_self, integral_rpow (Or.inl (by norm_num))]
    norm_num
    ring
  have hB (s : ℝ) (hs : s ∈ Ioo x 1) :
      ‖s⁻¹ * hpl w s‖ ≤ (2 * C) * (1 - s) ^ (-(1 / 2) : ℝ) := by
    have hs0 := hx0.trans hs.1
    have hs' : s ∈ Ico (1 / 2 : ℝ) 1 := ⟨hx.1.trans hs.1.le, hs.2⟩
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs0.le)]
    have hi' : s⁻¹ ≤ 2 := by rw [inv_eq_one_div, div_le_iff₀ hs0]; linarith [hs'.1]
    calc
      _ ≤ 2 * (C * (1 - s) ^ (-(1 / 2) : ℝ)) :=
        mul_le_mul hi' (h s hs') (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  simp only [kernel_zero] at hi
  rw [abs_sub_comm, hv, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ s in x..1, ‖s⁻¹ * hpl w s‖ := intervalIntegral.norm_integral_le_integral_norm hx.2.le
    _ ≤ ∫ s in x..1, (2 * C) * (1 - s) ^ (-(1 / 2) : ℝ) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hx.2.le hi.norm (hP.const_mul _) hB
    _ = _ := by rw [intervalIntegral.integral_const_mul, hV]; ring

private theorem i2P2UU_tendsto_H1_pow_mul {f : ℝ → ℝ} {C : ℝ}
    (hf : ∀ t ∈ Ico (1 / 2 : ℝ) 1, |f t| ≤ C * (1 - t) ^ (1 / 2 : ℝ))
    (n : ℕ) :
    Tendsto (fun t => hpl [one] t ^ n * f t) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨D, hD, h⟩ := abs_log_pow_le n (δ := 1 / 4) (by norm_num)
  have hz : Tendsto (fun t : ℝ => (1 - t) ^ (1 / 4 : ℝ)) (𝓝[<] 1) (𝓝 0) :=
    (tendsto_rpow_nhdsGT_zero (by norm_num)).comp tendsto_one_sub_nhdsLT_one
  have hb := hz.const_mul (D * C)
  rw [mul_zero] at hb
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [Ico_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with t ht
  have ht0 : 0 < t := by linarith [ht.1]
  have ht1 := sub_pos.mpr ht.2
  rw [Real.norm_eq_abs, abs_mul, abs_pow, hpl_one ⟨ht0, ht.2⟩, abs_neg]
  calc
    _ ≤ (D * (1 - t) ^ (-(1 / 4) : ℝ)) * (C * (1 - t) ^ (1 / 2 : ℝ)) :=
      mul_le_mul (h _ ⟨ht1, sub_le_self 1 ht0.le⟩) (hf t ht) (abs_nonneg _) (by positivity)
    _ = D * C * ((1 - t) ^ (-(1 / 4) : ℝ) * (1 - t) ^ (1 / 2 : ℝ)) := by ring
    _ = _ := by rw [← rpow_add ht1]; norm_num

private theorem i2P2UU_tendsto_H1_pow_mul_log (n : ℕ) :
    Tendsto (fun t => hpl [one] t ^ n * log t) (𝓝[<] 1) (𝓝 0) := by
  refine i2P2UU_tendsto_H1_pow_mul (C := 2) (fun t ht => ?_) n
  have ht0 : 0 < t := by linarith [ht.1]
  have ht1 := sub_pos.mpr ht.2
  have h := one_sub_inv_le_log_of_pos ht0
  have e : t⁻¹ - 1 = (1 - t) / t := by field_simp [ht0.ne']
  rw [abs_of_nonpos (log_nonpos ht0.le ht.2.le)]
  calc
    _ ≤ (1 - t) / t := by rw [← e]; linarith
    _ ≤ (1 - t) / (1 / 2) := div_le_div_of_nonneg_left ht1.le (by norm_num) ht.1
    _ = 2 * (1 - t) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      conv_lhs => rw [← rpow_one (1 - t)]
      exact rpow_le_rpow_of_exponent_ge ht1 (sub_le_self 1 ht0.le) (by norm_num)

private theorem i2P2UU_tendsto_H1_pow_mul_hpl_sub {w : List Letter}
    (hw : ¬AllZero (zero :: w)) (n : ℕ) :
    Tendsto (fun t => hpl [one] t ^ n * (hpl (zero :: w) t - hpl (zero :: w) 1))
      (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨_, _, h⟩ := i2P2UU_hpl_one_sub_bound hw
  exact i2P2UU_tendsto_H1_pow_mul h n

/-- The antiderivative at the upper end of the outer integration interval. -/
theorem tendsto_i2P2UUPrimitive_one :
    Tendsto (i2P2UUPrimitive (π ^ 2 / 6) zeta3) (𝓝[<] 1)
      (𝓝 (216 * zeta5 - 6 * π ^ 2 * zeta3 - 9 / 5 * π ^ 4 + 84 * zeta3)) := by
  let a := π ^ 2 / 6
  let b := zeta3
  have hL := tendsto_log_one
  have h01 := tendsto_hpl_of_head_ne_one (u := [zero, one]) (by decide)
  have h001 := tendsto_hpl_of_head_ne_one (u := [zero, zero, one]) (by decide)
  have h011 := tendsto_hpl_of_head_ne_one (u := [zero, one, one]) (by decide)
  have h0001 := tendsto_hpl_of_head_ne_one (u := [zero, zero, zero, one]) (by decide)
  have h0011 := tendsto_hpl_of_head_ne_one (u := [zero, zero, one, one]) (by decide)
  have h0101 := tendsto_hpl_of_head_ne_one (u := [zero, one, zero, one]) (by decide)
  have h0111 := tendsto_hpl_of_head_ne_one (u := [zero, one, one, one]) (by decide)
  have h00001 := tendsto_hpl_of_head_ne_one (u := [zero, zero, zero, zero, one]) (by decide)
  have h00011 := tendsto_hpl_of_head_ne_one (u := [zero, zero, zero, one, one]) (by decide)
  have h00101 := tendsto_hpl_of_head_ne_one (u := [zero, zero, one, zero, one]) (by decide)
  have h00111 := tendsto_hpl_of_head_ne_one (u := [zero, zero, one, one, one]) (by decide)
  have h01001 := tendsto_hpl_of_head_ne_one (u := [zero, one, zero, zero, one]) (by decide)
  have h01011 := tendsto_hpl_of_head_ne_one (u := [zero, one, zero, one, one]) (by decide)
  have h01101 := tendsto_hpl_of_head_ne_one (u := [zero, one, one, zero, one]) (by decide)
  have h01111 := tendsto_hpl_of_head_ne_one (u := [zero, one, one, one, one]) (by decide)
  have hD01 := i2P2UU_tendsto_H1_pow_mul_hpl_sub (w := [one]) (by decide)
  have hD001 := i2P2UU_tendsto_H1_pow_mul_hpl_sub (w := [zero, one]) (by decide)
  have hD011 := i2P2UU_tendsto_H1_pow_mul_hpl_sub (w := [one, one]) (by decide)
  have hD0011 := i2P2UU_tendsto_H1_pow_mul_hpl_sub (w := [zero, one, one]) (by decide)
  have hD0101 := i2P2UU_tendsto_H1_pow_mul_hpl_sub (w := [one, zero, one]) (by decide)
  have h0_sum :=
    ((((((((i2P2UU_tendsto_H1_pow_mul_log 2).mul (hL.pow 2)).const_mul (-3 / 2)).add
    (((i2P2UU_tendsto_H1_pow_mul_log 3).mul (hL.pow 1)).const_mul (-7))).add
    (((i2P2UU_tendsto_H1_pow_mul_log 2).mul (hL.pow 1)).const_mul (-9))).add
    ((i2P2UU_tendsto_H1_pow_mul_log 4).const_mul (-37 / 4))).add ((i2P2UU_tendsto_H1_pow_mul_log
    3).const_mul (-21))).add ((i2P2UU_tendsto_H1_pow_mul_log 2).const_mul ((-21) + ((-12) * a))))
  have h1_sum :=
    (((((((((((((i2P2UU_tendsto_H1_pow_mul_log 0).mul (hL.pow 2)).mul h01).const_mul (-3)).add
    ((((i2P2UU_tendsto_H1_pow_mul_log 1).mul (hL.pow 1)).mul h01).const_mul (-6))).add
    ((((i2P2UU_tendsto_H1_pow_mul_log 0).mul (hL.pow 1)).mul h01).const_mul (-18))).add
    (((i2P2UU_tendsto_H1_pow_mul_log 2).mul h01).const_mul (-12))).add
    (((i2P2UU_tendsto_H1_pow_mul_log 1).mul h01).const_mul (-18))).add
    (((i2P2UU_tendsto_H1_pow_mul_log 0).mul h01).const_mul ((-42) + ((-24) * a)))).add ((hD01
    3).const_mul 28)).add ((hD01 2).const_mul 36)).add ((hD01 1).const_mul ((-24) * a))).add
    (h01.const_mul (((-72) * a) + (48 * b))))
  have h2_sum :=
    ((((((((i2P2UU_tendsto_H1_pow_mul_log 0).mul (hL.pow 1)).mul h001).const_mul 3).add
    (((i2P2UU_tendsto_H1_pow_mul_log 1).mul h001).const_mul (-6))).add
    (((i2P2UU_tendsto_H1_pow_mul_log 0).mul h001).const_mul 18)).add ((hD001 2).const_mul 24)).add
    (h001.const_mul 42))
  have h3_sum :=
    ((((((((i2P2UU_tendsto_H1_pow_mul_log 0).mul (hL.pow 1)).mul h011).const_mul (-21)).add
    (((i2P2UU_tendsto_H1_pow_mul_log 1).mul h011).const_mul 6)).add
    (((i2P2UU_tendsto_H1_pow_mul_log 0).mul h011).const_mul (-54))).add ((hD011 2).const_mul
    (-48))).add (h011.const_mul (42 + ((-96) * a))))
  have h4_sum :=
    ((((i2P2UU_tendsto_H1_pow_mul_log 0).mul h0001).const_mul (-12)).add (h0001.const_mul (-18)))
  have h5_sum :=
    (((((i2P2UU_tendsto_H1_pow_mul_log 0).mul h0011).const_mul 36).add ((hD0011 1).const_mul
    96)).add (h0011.const_mul 234))
  have h6_sum :=
    (((((i2P2UU_tendsto_H1_pow_mul_log 0).mul h0101).const_mul (-6)).add ((hD0101 1).const_mul
    48)).add (h0101.const_mul 90))
  have h7_sum :=
    ((((i2P2UU_tendsto_H1_pow_mul_log 0).mul h0111).const_mul (-84)).add (h0111.const_mul (-90)))
  have h8_sum :=
    (h00001.const_mul 12)
  have h9_sum :=
    (h00011.const_mul 168)
  have h10_sum :=
    (h00101.const_mul 108)
  have h11_sum :=
    (h00111.const_mul (-78))
  have h12_sum :=
    (h01001.const_mul 54)
  have h13_sum :=
    (h01011.const_mul (-6))
  have h14_sum :=
    (h01101.const_mul 48)
  have h15_sum :=
    (h01111.const_mul 126)
  have hh :=
    (((((((((((((((h0_sum.add h1_sum).add h2_sum).add h3_sum).add h4_sum).add h5_sum).add
    h6_sum).add h7_sum).add h8_sum).add h9_sum).add h10_sum).add h11_sum).add h12_sum).add
    h13_sum).add h14_sum).add h15_sum)
  simp only [mul_zero, zero_mul, add_zero, zero_add] at hh
  have hv := hh.congr (f₂ := i2P2UUPrimitive a b) (fun t => by
    unfold i2P2UUPrimitive
    rw [hpl_zero_one_at_one, hpl_zero_zero_one_at_one,
      hpl_zero_one_one_at_one, hpl_zero_zero_one_one_at_one, hpl_zero_one_zero_one_at_one]
    unfold a b
    ring)
  convert hv using 2
  rw [hpl_zero_one_at_one]
  rw [hpl_zero_zero_one_at_one]
  rw [hpl_zero_one_one_at_one]
  rw [hpl_zero_zero_zero_one_at_one]
  rw [hpl_zero_zero_one_one_at_one]
  rw [hpl_zero_one_zero_one_at_one]
  rw [hpl_zero_one_one_one_at_one]
  rw [hpl_zero_zero_zero_zero_one_at_one]
  rw [hpl_zero_zero_zero_one_one_at_one]
  rw [hpl_zero_zero_one_zero_one_at_one]
  rw [hpl_zero_zero_one_one_one_at_one]
  rw [hpl_zero_one_zero_zero_one_at_one]
  rw [hpl_zero_one_zero_one_one_at_one]
  rw [hpl_zero_one_one_zero_one_at_one]
  rw [hpl_zero_one_one_one_one_at_one]
  unfold a b
  ring

end QED.ThreeLoopD
