/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1CorrFinH
public import QED.ThreeLoopE.SetEI1CorrFinE
import QED.Polylog.FinitePartLog
import Mathlib.Tactic.Ring

/-!
# The value of `i1TabCorr`

The closed form of the correction `i1TabCorr` in `log 2`, `ζ(2)`, `ζ(3)`, `ζ(5)`, `Li₄(1/2)`.

## Main results

* `QED.ThreeLoopE.i1TabCorr_eq`: the value.
-/

public section

open Real
open QED.Polylog QED.Polylog.HPL QED.Polylog.HPL4

namespace QED.ThreeLoopE

theorem i1Corr_fp_div {f : ℝ → ℝ} {c : ℝ} (h : HasFP f c) (q : ℝ) :
    FP (fun g => f g / q) = c / q := by
  have h1 := (h.const_mul q⁻¹).congr (g := fun g => f g / q) fun g _ => by ring
  rw [h1.fp_eq]
  ring

theorem i1Corr_fp_zero {f l : ℝ → ℝ} {c : ℝ} (h : HasFP (fun g => f g * l g ^ 0) c) : FP f = c :=
  (h.congr fun g _ => by ring).fp_eq

theorem i1CorrE1_eq : i1CorrE1 = -4 * (π ^ 2 / 6 * zeta3) - 9 / 4 * zeta5 := by
  simp only [i1CorrE1, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [i1Corr_fp_div i1CorrELt0_hasFP,
    i1Corr_fp_div i1CorrELt1_hasFP,
    i1Corr_fp_div i1CorrELt2_hasFP,
    i1Corr_fp_div i1CorrELt3_hasFP]
  simp only [i1CorrELt0V, i1CorrELt1V, i1CorrELt2V, i1CorrELt3V]
  hpl_cert_simp
  ring

theorem i1CorrC3_eq : i1CorrC3 = 5 / 4 * zeta5 - 11 / 2 * (π ^ 2 / 6 * zeta3) := by
  simp only [i1CorrC3, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [i1Corr_fp_div i1CorrPhiGt0_hasFP,
    i1Corr_fp_div i1CorrPhiGt1_hasFP]
  simp only [i1CorrPhiGt0V, i1CorrPhiGt1V]
  hpl_cert_simp
  ring

theorem i1CorrC4_eq : i1CorrC4 = -15 / 4 * zeta5 - π ^ 2 / 6 * zeta3 := by
  simp only [i1CorrC4, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [i1Corr_fp_div i1CorrPhiLt0_hasFP,
    i1Corr_fp_div i1CorrPhiLt1_hasFP]
  simp only [i1CorrPhiLt0V, i1CorrPhiLt1V]
  hpl_cert_simp
  ring

theorem i1CorrC6_eq : i1CorrC6Gt + i1CorrC6Lt =
    -log 2 ^ 4 / 12 - 5 / 2 * (π ^ 2 / 6 * log 2 ^ 2) - 463 / 80 * (π ^ 2 / 6) ^ 2 +
      117 / 16 * (π ^ 2 / 6 * zeta3) - 9 / 2 * (π ^ 2 / 6 * log 2) - 9 / 8 * zeta3 +
      67 / 16 * zeta5 - 2 * Li 4 (1 / 2) := by
  simp only [i1CorrC6Gt, i1CorrC6Lt, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [i1Corr_fp_div i1CorrHGt0_hasFP,
    i1Corr_fp_div i1CorrHGt1_hasFP,
    i1Corr_fp_div i1CorrHLt0_hasFP,
    i1Corr_fp_div i1CorrHLt1_hasFP]
  simp only [i1CorrHGt0V, i1CorrHGt1V, i1CorrHLt0V, i1CorrHLt1V]
  hpl_cert_simp
  ring

theorem i1CorrShift_eq : i1CorrShiftGt + i1CorrShiftLt =
    log 2 ^ 5 / 240 - π ^ 2 / 6 * log 2 ^ 3 / 3 + 61 / 80 * ((π ^ 2 / 6) ^ 2 * log 2) +
      3 / 2 * (π ^ 2 / 6 * log 2 ^ 2) + 9 / 8 * (zeta3 * log 2) := by
  rw [i1CorrShiftGt, i1CorrShiftLt, i1Corr_fp_zero i1CorrHGt0Shift_hasFP,
    i1Corr_fp_zero i1CorrHGt1Shift_hasFP, i1Corr_fp_zero i1CorrHLt0Shift_hasFP,
    i1Corr_fp_zero i1CorrHLt1Shift_hasFP]
  simp only [i1CorrHGt0ShiftV, i1CorrHGt1ShiftV, i1CorrHLt0ShiftV, i1CorrHLt1ShiftV]
  hpl_cert_simp
  ring

/-- **The value of the correction `i1TabCorr`.** -/
theorem i1TabCorr_eq : i1TabCorr =
    log 2 ^ 5 / 240 - π ^ 2 / 6 * log 2 ^ 3 / 3 - log 2 ^ 4 / 12 +
      61 / 80 * ((π ^ 2 / 6) ^ 2 * log 2) - π ^ 2 / 6 * log 2 ^ 2 - 463 / 80 * (π ^ 2 / 6) ^ 2 -
      51 / 16 * (π ^ 2 / 6 * zeta3) - 9 / 2 * (π ^ 2 / 6 * log 2) + 9 / 8 * (zeta3 * log 2) -
      9 / 8 * zeta3 - 9 / 16 * zeta5 - 2 * Li 4 (1 / 2) := by
  rw [i1TabCorr, i1CorrE1_eq, i1CorrC3_eq, i1CorrC4_eq, i1CorrC6_eq, i1CorrShift_eq]
  ring

end QED.ThreeLoopE

end
