/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI7D1FiberData
public import QED.Polylog.Zeta5
public import Mathlib.MeasureTheory.Function.JacobianOneDim
import QED.Polylog.HPLValues
import QED.Polylog.HPLValues3
import QED.Polylog.HPLValues4
import QED.Polylog.HPLValues5
import QED.Polylog.HPLValuesAlt4
import QED.Polylog.HPLValuesTrailing
import QED.Polylog.LiHalf
import QED.ThreeLoopE.SetEMastersI6DerivativeCompact

/-!
# The outer integral of the derivative of the dotted I7

The fiber function integrates over `0 < b < 1` to `2 / 15 π⁴ - 6 π² ζ(3) + 64 ζ(5)`. In the odds
coordinate each half of the interval prefixes the words with the letters `0` and `-1`, so the
integral is a rational combination of endpoint values of weights four and five.
-/

public section

open MeasureTheory Set Real QED.Polylog QED.Polylog.HPL QED.Polylog.ParamHPL

namespace QED.ThreeLoopE

private theorem i7d1_kernel_sum {a : Letter} (ha : a ≠ Letter.one)
    (c : List (ℝ × List Letter)) (hc : ∀ e ∈ c, ¬AllZero (a :: e.2)) :
    IntervalIntegrable (fun s => a.kernel s * hplSum c s) volume 0 1 ∧
      (∫ s in (0 : ℝ)..1, a.kernel s * hplSum c s) = hplSum (prepend a c) 1 := by
  induction c with
  | nil => simp
  | cons e c ih =>
    obtain ⟨hi, hv⟩ := ih fun e' he' => hc e' (by simp [he'])
    have h0 := hc e (by simp)
    have h1 := (intervalIntegrable_kernel_mul_hpl_one ha h0).const_mul e.1
    have he : (fun s => a.kernel s * hplSum (e :: c) s) =
        fun s => e.1 * (a.kernel s * hpl e.2 s) + a.kernel s * hplSum c s := by
      funext s
      rw [hplSum_cons]
      ring
    rw [he]
    refine ⟨h1.add hi, ?_⟩
    rw [intervalIntegral.integral_add h1 hi, hv, intervalIntegral.integral_const_mul,
      prepend_cons, hplSum_cons, hpl_cons_of_not_allZero h0]

private theorem i7d1_odds_integral (A B : List (ℝ × List Letter))
    (hA : ∀ e ∈ A, ¬AllZero e.2) :
    IntegrableOn (fun s => ((1 + s) ^ 2)⁻¹ * i7d1Odds A B s) (Ioo 0 1) ∧
      (∫ s in Ioo (0 : ℝ) 1, ((1 + s) ^ 2)⁻¹ * i7d1Odds A B s) =
        hplSum (prepend .zero A) 1 + hplSum (prepend .negOne B) 1 -
          hplSum (prepend .negOne A) 1 := by
  obtain ⟨h0, v0⟩ := i7d1_kernel_sum (a := .zero) (by decide) A fun e he h =>
    hA e he (allZero_cons.1 h).2
  obtain ⟨h1, v1⟩ := i7d1_kernel_sum (a := .negOne) (by decide) A fun e _ h =>
    absurd (allZero_cons.1 h).1 (by decide)
  obtain ⟨h2, v2⟩ := i7d1_kernel_sum (a := .negOne) (by decide) B fun e _ h =>
    absurd (allZero_cons.1 h).1 (by decide)
  have he (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      Letter.zero.kernel s * hplSum A s + Letter.negOne.kernel s * hplSum B s -
        Letter.negOne.kernel s * hplSum A s = ((1 + s) ^ 2)⁻¹ * i7d1Odds A B s := by
    have hs0 := hs.1
    have hs1 : 0 < 1 + s := by linarith
    rw [Letter.kernel_zero, Letter.kernel_negOne, i7d1Odds]
    field_simp
    ring
  have hi := (h0.add h2).sub h1
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hi
  refine ⟨(integrableOn_congr_fun he measurableSet_Ioo).1 hi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioo he, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub (h0.add h2) h1, intervalIntegral.integral_add h0 h2, v0, v1, v2]

/-- The endpoint combination of weights four and five. -/
theorem i7d1_endpoint_value :
    (hplSum (prepend .zero i7d1LowA) 1 + hplSum (prepend .negOne i7d1LowB) 1 -
        hplSum (prepend .negOne i7d1LowA) 1) +
      (hplSum (prepend .zero i7d1HighA) 1 + hplSum (prepend .negOne i7d1HighB) 1 -
        hplSum (prepend .negOne i7d1HighA) 1) =
      2 / 15 * π ^ 4 - 6 * π ^ 2 * zeta3 + 64 * zeta5 := by
  simp only [i7d1LowA, i7d1LowB, i7d1HighA, i7d1HighB, prepend_cons, prepend_nil, hplSum_cons,
    hplSum_nil]
  rw [hpl_negOne_at_one, hpl_zero_negOne_at_one, hpl_negOne_zero_at_one, hpl_negOne_negOne_at_one,
    hpl_zero_zero_negOne_at_one, hpl_zero_negOne_zero_at_one, hpl_zero_negOne_negOne_at_one,
    hpl_negOne_zero_zero_at_one, hpl_negOne_zero_negOne_at_one,
    hpl_negOne_negOne_zero_at_one, hpl_negOne_negOne_negOne_at_one,
    hpl_zero_zero_negOne_zero_at_one, hpl_zero_negOne_zero_negOne_at_one,
    hpl_zero_negOne_negOne_zero_at_one, hpl_zero_negOne_negOne_negOne_at_one,
    hpl_negOne_zero_zero_zero_at_one, hpl_negOne_zero_zero_negOne_at_one,
    hpl_negOne_zero_negOne_zero_at_one, hpl_negOne_zero_negOne_negOne_at_one,
    hpl_negOne_negOne_zero_zero_at_one, hpl_negOne_negOne_zero_negOne_at_one,
    hpl_negOne_negOne_negOne_zero_at_one, hpl_negOne_negOne_negOne_negOne_at_one,
    hpl_zero_zero_zero_negOne_zero_at_one, hpl_zero_zero_zero_negOne_negOne_at_one,
    hpl_zero_zero_zero_one_zero_at_one, hpl_zero_zero_negOne_zero_zero_at_one,
    hpl_zero_zero_negOne_zero_negOne_at_one, hpl_zero_zero_negOne_negOne_zero_at_one,
    hpl_zero_zero_negOne_negOne_negOne_at_one, hpl_zero_negOne_zero_zero_zero_at_one,
    hpl_zero_negOne_zero_zero_negOne_at_one, hpl_zero_negOne_zero_negOne_zero_at_one,
    hpl_zero_negOne_zero_negOne_negOne_at_one, hpl_zero_negOne_zero_one_zero_at_one,
    hpl_zero_negOne_negOne_zero_zero_at_one, hpl_zero_negOne_negOne_zero_negOne_at_one,
    hpl_zero_negOne_negOne_negOne_zero_at_one, hpl_zero_negOne_negOne_negOne_negOne_at_one,
    hpl_negOne_zero_zero_zero_zero_at_one, hpl_negOne_zero_zero_zero_negOne_at_one,
    hpl_negOne_zero_zero_negOne_zero_at_one, hpl_negOne_zero_zero_negOne_negOne_at_one,
    hpl_negOne_zero_zero_one_zero_at_one, hpl_negOne_zero_negOne_zero_zero_at_one,
    hpl_negOne_zero_negOne_zero_negOne_at_one, hpl_negOne_zero_negOne_negOne_zero_at_one,
    hpl_negOne_zero_negOne_negOne_negOne_at_one, hpl_negOne_negOne_zero_zero_zero_at_one,
    hpl_negOne_negOne_zero_zero_negOne_at_one, hpl_negOne_negOne_zero_negOne_zero_at_one,
    hpl_negOne_negOne_zero_negOne_negOne_at_one, hpl_negOne_negOne_zero_one_zero_at_one,
    hpl_negOne_negOne_negOne_zero_zero_at_one, hpl_negOne_negOne_negOne_zero_negOne_at_one,
    hpl_negOne_negOne_negOne_negOne_zero_at_one,
    hpl_negOne_negOne_negOne_negOne_negOne_at_one]
  ring

private theorem i7d1_low_half :
    IntegrableOn i7d1Fiber (Ioo 0 (1 / 2)) ∧
      (∫ b in Ioo (0 : ℝ) (1 / 2), i7d1Fiber b) =
        ∫ s in Ioo (0 : ℝ) 1, ((1 + s) ^ 2)⁻¹ * i7d1Odds i7d1LowA i7d1LowB s := by
  have he (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      ((1 + s) ^ 2)⁻¹ * i7d1Odds i7d1LowA i7d1LowB s =
        ((1 + s) ^ 2)⁻¹ * i7d1Fiber (i6ShareOfOdds s) := by
    have h1 : 0 < 1 + s := by linarith [hs.1]
    have h2 : i6ShareOfOdds s / (1 - i6ShareOfOdds s) = s := by
      unfold i6ShareOfOdds
      have h3 : 1 - s / (1 + s) = 1 / (1 + s) := by field_simp; ring
      rw [h3]
      field_simp
    rw [i7d1Fiber, ite_eq_left (i6_shareOfOdds_mem hs).2, h2]
  refine ⟨(i6_integrable_shareOfOdds _).2 ?_, ?_⟩
  · exact (integrableOn_congr_fun he measurableSet_Ioo).1
      (i7d1_odds_integral i7d1LowA i7d1LowB (by simp [i7d1LowA, AllZero])).1
  · rw [i6_integral_shareOfOdds, setIntegral_congr_fun measurableSet_Ioo he]

private theorem i7d1_high_half :
    IntegrableOn i7d1Fiber (Ioo (1 / 2) 1) ∧
      (∫ b in Ioo (1 / 2 : ℝ) 1, i7d1Fiber b) =
        ∫ s in Ioo (0 : ℝ) 1, ((1 + s) ^ 2)⁻¹ * i7d1Odds i7d1HighA i7d1HighB s := by
  have he (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      ((1 + s) ^ 2)⁻¹ * i7d1Odds i7d1HighA i7d1HighB s =
        ((1 + s) ^ 2)⁻¹ * i7d1Fiber (1 - i6ShareOfOdds s) := by
    have h1 : 0 < 1 + s := by linarith [hs.1]
    have h2 : i6ShareOfOdds s / (1 - i6ShareOfOdds s) = s := by
      unfold i6ShareOfOdds
      have h3 : 1 - s / (1 + s) = 1 / (1 + s) := by field_simp; ring
      rw [h3]
      field_simp
    rw [i7d1Fiber, ite_eq_right (by linarith [(i6_shareOfOdds_mem hs).2]), sub_sub_cancel, h2]
  have hI : IntegrableOn (fun b => i7d1Fiber (1 - b)) (Ioo (0 : ℝ) (1 / 2)) := by
    refine (i6_integrable_shareOfOdds fun b => i7d1Fiber (1 - b)).2 ?_
    exact (integrableOn_congr_fun he measurableSet_Ioo).1
      (i7d1_odds_integral i7d1HighA i7d1HighB (by simp [i7d1HighA, AllZero])).1
  have hv : (∫ b in Ioo (0 : ℝ) (1 / 2), i7d1Fiber (1 - b)) =
      ∫ s in Ioo (0 : ℝ) 1, ((1 + s) ^ 2)⁻¹ * i7d1Odds i7d1HighA i7d1HighB s := by
    rw [i6_integral_shareOfOdds fun b => i7d1Fiber (1 - b),
      setIntegral_congr_fun measurableSet_Ioo he]
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)] at hI
  refine ⟨?_, ?_⟩
  · have h := (hI.comp_sub_left 1).symm
    norm_num at h
    rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)] at h
  · rw [← hv, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num),
      ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_comp_sub_left i7d1Fiber 1]
    norm_num

/-- **The outer integral.** The fiber function integrates to the linear coefficient. -/
theorem i7d1_integral_fiber :
    IntegrableOn i7d1Fiber (Ioo 0 1) ∧
      (∫ b in Ioo (0 : ℝ) 1, i7d1Fiber b) =
        2 / 15 * π ^ 4 - 6 * π ^ 2 * zeta3 + 64 * zeta5 := by
  obtain ⟨h0, v0⟩ := i7d1_low_half
  obtain ⟨h1, v1⟩ := i7d1_high_half
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)] at h0 h1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)] at v0 v1
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals h0 h1, v0, v1,
    (i7d1_odds_integral i7d1LowA i7d1LowB (by simp [i7d1LowA, AllZero])).2,
    (i7d1_odds_integral i7d1HighA i7d1HighB (by simp [i7d1HighA, AllZero])).2]
  exact ⟨h0.trans h1, i7d1_endpoint_value⟩

end QED.ThreeLoopE
