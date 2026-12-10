/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.LadderBridgeSubtractions
import QED.DimReg.TwoLoopBridgeLP
import Mathlib.Tactic.Linarith

/-!
# The radial endpoint estimates for the ladder line

The electron weight in the Cheng–Wu frame of
`QED/TwoLoop/UnitLGraphReduceChengWu.lean` becomes the radial gate of
`QED/DimReg/LadderBridgeSubtractions.lean`. Its approach to one at
radial infinity gives a positive power in the subtracted terms.
-/

public section

namespace QED.DimReg.LadderBridge

open Complex

/-- The gate is bounded by one on the positive radial axis. -/
theorem norm_ladderRadialGate_le {l : ℂ} (hl : ‖l‖ ≤ 1 / 1000)
    {r u : ℝ} (hr : 0 < r) (hu : 0 < u) : ‖ladderRadialGate l r u‖ ≤ 1 := by
  by_cases h : r < u
  · have hs : 0 < 1 - r / u := sub_pos.mpr ((div_lt_one hu).mpr h)
    have hs' : 1 - r / u ≤ 1 := by linarith [div_pos hr hu]
    have hrl : -(1 / 1000 : ℝ) ≤ l.re := by
      linarith [neg_abs_le l.re, abs_re_le_norm l]
    rw [ladderRadialGate, ite_eq_left h, norm_cpow_eq_rpow_re_of_pos hs]
    apply Real.rpow_le_one hs.le hs'
    simp only [add_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
    linarith
  · simp [ladderRadialGate, h]

private theorem ladder_log_one_sub_bound {s : ℝ} (hs : 0 < s) (hsmall : s ≤ 1 / 4) :
    |Real.log (1 - s)| ≤ 2 * s := by
  have ha : 0 < 1 - s := by linarith
  have hb : 1 - s ≤ 1 := by linarith
  rw [abs_of_nonpos (Real.log_nonpos ha.le hb)]
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr ha)
  rw [Real.log_inv] at hlog
  refine hlog.trans ?_
  rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ ha]
  nlinarith [mul_nonneg hs.le (show 0 ≤ 1 - 2 * s by linarith)]

/-- Subtracting the large-radius value gains a positive power of (r/u). -/
theorem norm_ladderRadialGate_sub_one {l : ℂ} (hl : ‖l‖ ≤ 1 / 1000)
    {r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    ‖ladderRadialGate l r u - 1‖ ≤ 8 * (r / u) ^ (1 / 4 : ℝ) := by
  let s := r / u
  have hs : 0 < s := div_pos hr hu
  by_cases hsmall : s ≤ 1 / 4
  · have hlt : r < u := (div_lt_one hu).mp (by linarith)
    have hb : 0 < 1 - s := by linarith
    have hc : ‖1 + 8 * l‖ ≤ 2 := by
      calc
        ‖(1 : ℂ) + 8 * l‖ ≤ ‖(1 : ℂ)‖ + ‖(8 : ℂ) * l‖ := norm_add_le _ _
        _ ≤ 2 := by rw [norm_mul]; norm_num; linarith
    have harg : ‖(Real.log (1 - s) : ℂ) * (1 + 8 * l)‖ ≤ 4 * s := by
      rw [norm_mul, norm_real, Real.norm_eq_abs]
      calc
        _ ≤ (2 * s) * 2 :=
          mul_le_mul (ladder_log_one_sub_bound hs hsmall) hc (norm_nonneg _) (by positivity)
        _ = 4 * s := by ring
    rw [ladderRadialGate, ite_eq_left hlt, show r / u = s by rfl, LPChange.cpow_ofReal_pos hb]
    have he := Complex.norm_exp_sub_one_le (harg.trans (by linarith))
    refine he.trans ((mul_le_mul_of_nonneg_left harg (by norm_num)).trans ?_)
    have hpow : s ≤ s ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_one s] at ⊢
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_ge hs (by linarith) (by norm_num : (1 / 4 : ℝ) ≤ 1))
    linarith
  · have hpow : (1 / 4 : ℝ) ≤ s ^ (1 / 4 : ℝ) := by
      calc
        (1 / 4 : ℝ) = (1 / 4 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ ≤ (1 / 4 : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        _ ≤ s ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) (le_of_not_ge hsmall) (by norm_num)
    calc
      ‖ladderRadialGate l r u - 1‖ ≤ ‖ladderRadialGate l r u‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith [norm_ladderRadialGate_le hl hr hu]
      _ ≤ 8 * (r / u) ^ (1 / 4 : ℝ) := by linarith

end QED.DimReg.LadderBridge
