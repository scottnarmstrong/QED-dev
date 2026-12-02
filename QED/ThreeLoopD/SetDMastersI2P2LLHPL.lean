/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2LLOuter
public import QED.Polylog.HPLLi

/-!
# Harmonic polylogarithms for the squared log-ratio moment

The shuffle of (H(0)) and (H(0,-1)) absorbs the two classical polylogarithms
in the formula for the ξ-integral into the single word (H(0,-1,0)).
The remaining kernel is rational in the integration variable and linear
in the weight-one functions.
-/

public section

open Real Set QED.Polylog QED.Polylog.HPL
open QED.Polylog.HPL.Letter

namespace QED.ThreeLoopD

/-- Single-word form of the alternating part of the second ξ moment. -/
theorem i2P2X_eq_hpl {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    i2P2X t = 12 * zeta3 - 4 * hpl [zero, zero, zero] t +
      8 * hpl [zero, negOne, zero] t + (2 * π ^ 2 / 3) * hpl [zero] t := by
  have h2 : hpl [zero, negOne] t = -Li₂ (-t) := hpl_replicate_zero_negOne 1 ht
  have h3 : hpl [zero, zero, negOne] t = -Li₃ (-t) := hpl_replicate_zero_negOne 2 ht
  have h := hpl_mul_hpl [zero] [zero, negOne] ht
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_singleton,
    hpl_zero, h2, h3] at h
  have h000 : hpl [zero, zero, zero] t = log t ^ 3 / 6 := by
    rw [hpl_of_allZero (by simp)]
    norm_num
  rw [hpl_zero, h000, i2P2X]
  linarith

/-- Rational and logarithmic factors multiplying the ξ moment. -/
theorem i2P2ll_kernel_eq_hpl {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (1 + t) / (t * (1 - t)) * i2P1FI t =
      3 / 2 + 3 / (2 * t) + (1 / 2 - 1 / (1 - t)) * hpl [zero] t +
        (1 / 2 - 1 / t - 3 / (2 * t ^ 2)) * hpl [one] t := by
  have ht0 := ht.1.ne'
  have ht1 := (sub_pos.mpr ht.2).ne'
  rw [hpl_zero, hpl_one ht, i2P1FI]
  field_simp
  ring

end QED.ThreeLoopD
