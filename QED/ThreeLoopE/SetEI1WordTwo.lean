/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.PVWordMatch
public import QED.ThreeLoopE.SetEI1Term
import QED.TwoLoop.UnitXCloseDilog

/-!
# Regularized words at infinity with the letters `1/2` and `2`

Values of `mwordInf` for words of length two, outermost letter first, and the two sums of them that
remain in the rows `Lt18` and `Lt19` of `i1TabWB1` at the root of their pole.

## Main results

* `QED.ThreeLoopE.i1W_zero_left`, `i1W_zero_right`, `i1W_same`: `[0, b]`, `[b, 0]`, `[b, b]`.
* `QED.ThreeLoopE.i1W_one_two`, `i1W_two_one`, `i1W_one_half`, `i1W_half_one`.
* `QED.ThreeLoopE.i1W_row18`, `QED.ThreeLoopE.i1W_row19`: the two sums vanish.
-/

public section

open Real Set Filter Topology QED.Polylog
open QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

theorem i1W_pair {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    mwordInf [a] * mwordInf [b] = mwordInf [a, b] + mwordInf [b, a] := by
  have h := mwordInf_mul [a] [b] (by simpa using ha) (by simpa using hb)
  simpa [HPL.shuffle, HPL.shuffleAux] using h

theorem i1W_zero_left {b : ℝ} (hb : 0 < b) :
    mwordInf [0, b] = π ^ 2 / 6 + log b ^ 2 / 2 := (mwordInf_pole hb).2.2.1

theorem i1W_zero_right {b : ℝ} (hb : 0 < b) :
    mwordInf [b, 0] = -(π ^ 2 / 6) - log b ^ 2 / 2 := (mwordInf_pole hb).2.1

theorem i1W_same {b : ℝ} (hb : 0 < b) : mwordInf [b, b] = log b ^ 2 / 2 := by
  have h := i1W_pair hb.le hb.le
  rw [mwordInf_singleton hb] at h
  linarith

private theorem dilogI_neg_one : dilogI (-1) = -(π ^ 2 / 12) := by
  have h1 : Tendsto dilogI (𝓝[>] (-1)) (𝓝 (dilogI (-1))) :=
    ((hasDerivAt_dilogI (by norm_num)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto Li₂ (𝓝[>] (-1)) (𝓝 (Li₂ (-1))) :=
    ((continuousOn_Li₂ (-1) (by norm_num)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT (by norm_num))).tendsto
  have h3 : dilogI =ᶠ[𝓝[>] (-1)] Li₂ := by
    filter_upwards [Ioo_mem_nhdsGT (show (-1 : ℝ) < 1 by norm_num)] with y hy
    exact dilogI_eq_Li₂ hy
  rw [tendsto_nhds_unique (h1.congr' h3) h2, Li₂_neg_one]
  ring

theorem i1W_one_two : mwordInf [1, 2] = π ^ 2 / 12 := by
  have h := dilog_inf (c := 2) two_pos
  rw [show (1 : ℝ) - 2 = -1 by norm_num, dilogI_neg_one] at h
  linarith

theorem i1W_two_one : mwordInf [2, 1] = -(π ^ 2 / 12) := by
  have h := i1W_pair (a := 1) (b := 2) zero_le_one zero_le_two
  rw [mwordInf_c1, i1W_one_two] at h
  linarith

theorem i1W_one_half : mwordInf [1, 1 / 2] = -(π ^ 2 / 12) + log 2 ^ 2 / 2 := by
  have h := lk_scale (c := 1 / 2) (a := 2) (b := 1) (by norm_num) two_pos one_pos
  rw [i1W_two_one, log_one, one_div, log_inv] at h
  norm_num at h ⊢
  linarith

theorem i1W_half_one : mwordInf [1 / 2, 1] = π ^ 2 / 12 - log 2 ^ 2 / 2 := by
  have h := i1W_pair (a := 1) (b := 1 / 2) zero_le_one (by norm_num)
  rw [mwordInf_c1, i1W_one_half] at h
  linarith

theorem i1W_two : mwordInf [2] = -log 2 := mwordInf_singleton two_pos

theorem i1W_half : mwordInf [1 / 2] = log 2 := by
  rw [mwordInf_singleton (by norm_num), one_div, log_inv, neg_neg]

/-- **The constants of the row `Lt18` cancel.** -/
theorem i1W_row18 : -13 * mwordInf [1, 0] - 4 * mwordInf [0, 1 / 2] - 4 * mwordInf [1, 2] -
    mwordInf [1 / 2, 1 / 2] + 7 * (mwordInf [1 / 2] * mwordInf [2]) - mwordInf [2, 2] +
    mwordInf [1 / 2, 0] + mwordInf [2, 1] + 5 * mwordInf [1, 1 / 2] + 4 * mwordInf [1 / 2] ^ 2 +
    4 * mwordInf [2] ^ 2 - 3 * (π ^ 2 / 6) = 0 := by
  have h : (0 : ℝ) < 1 / 2 := by norm_num
  rw [mwordInf_c10, i1W_zero_left h, i1W_one_two, i1W_same h, i1W_half, i1W_two, i1W_same two_pos,
    i1W_zero_right h, i1W_two_one, i1W_one_half, one_div, log_inv]
  ring

/-- **The constants of the row `Lt19` cancel.** -/
theorem i1W_row19 : -2 * mwordInf [0, 1] + mwordInf [0, 1 / 2] + mwordInf [1, 2] -
    mwordInf [1, 1 / 2] + mwordInf [1, 0] - mwordInf [1 / 2] ^ 2 -
    2 * (mwordInf [1 / 2] * mwordInf [2]) - mwordInf [2] ^ 2 + π ^ 2 / 6 = 0 := by
  have h : (0 : ℝ) < 1 / 2 := by norm_num
  rw [mwordInf_c01, i1W_zero_left h, i1W_one_two, i1W_one_half, mwordInf_c10, i1W_half, i1W_two,
    one_div, log_inv]
  ring

end QED.ThreeLoopE

end
