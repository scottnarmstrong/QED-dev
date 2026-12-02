/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPLBasic
import QED.Polylog.HPLLowWeight
import QED.Polylog.HPLLyndon3

/-!
# Endpoint normalization of the low-branch ordinary HPLs

These shuffle identities move the leading singular logarithms and
the trailing zero logarithms outside the convergent words.
-/

public section

open Set Real QED.Polylog.HPL
open QED.Polylog.HPL.Letter

namespace QED.ThreeLoopD

theorem i2P2Ul_low_norm_10 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [one,zero] t = log t*hpl [one] t-hpl [zero,one] t := by
  rw [hpl_one_zero ht,hpl_one ht,hpl_zero_one ht]
  ring

theorem i2P2Ul_low_norm_m0 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [negOne,zero] t = log t*hpl [negOne] t-hpl [zero,negOne] t := by
  rw [hpl_negOne_zero ht,hpl_negOne ht,hpl_zero_negOne ht]
  ring

theorem i2P2Ul_low_norm_010 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [zero,one,zero] t = log t*hpl [zero,one] t-2*hpl [zero,zero,one] t := by
  rw [hpl_zero_one_zero ht,hpl_zero_one ht,hpl_zero_zero_one ht]

theorem i2P2Ul_low_norm_0m0 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [zero,negOne,zero] t = log t*hpl [zero,negOne] t-2*hpl [zero,zero,negOne] t := by
  rw [hpl_zero_negOne_zero ht,hpl_zero_negOne ht,hpl_zero_zero_negOne ht]
  ring

theorem i2P2Ul_low_norm_100 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [one,zero,zero] t = log t^2*hpl [one] t/2-log t*hpl [zero,one] t+
      hpl [zero,zero,one] t := by
  rw [hpl_one_zero_zero ht,hpl_one ht,hpl_zero_one ht,hpl_zero_zero_one ht]
  ring

theorem i2P2Ul_low_norm_110 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [one,one,zero] t = log t*hpl [one] t^2/2-hpl [one] t*hpl [zero,one] t+
      hpl [zero,one,one] t := by
  rw [hpl_one_one_zero ht,hpl_one ht,hpl_zero_one ht]
  ring

theorem i2P2Ul_low_norm_1m0 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [one,negOne,zero] t = log t*hpl [one] t*hpl [negOne] t-
      log t*hpl [negOne,one] t-hpl [one] t*hpl [zero,negOne] t+hpl [zero,negOne,one] t := by
  have h := hpl_mul_hpl [one] [negOne] ht
  simp [shuffle,shuffleAux,hpl_one ht] at h
  rw [hpl_one_negOne_zero ht,hpl_one_zero_negOne ht,hpl_one ht,hpl_zero_negOne ht]
  linear_combination -log t*h

theorem i2P2Ul_low_norm_m00 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [negOne,zero,zero] t = log t^2*hpl [negOne] t/2-log t*hpl [zero,negOne] t+
      hpl [zero,zero,negOne] t := by
  rw [hpl_negOne_zero_zero ht,hpl_negOne ht,hpl_zero_negOne ht,hpl_zero_zero_negOne ht]
  ring

theorem i2P2Ul_low_norm_m10 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [negOne,one,zero] t = log t*hpl [negOne,one] t-hpl [zero,negOne,one] t-
      hpl [negOne,zero,one] t :=
  hpl_negOne_one_zero ht

theorem i2P2Ul_low_norm_mm0 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [negOne,negOne,zero] t = log t*hpl [negOne,negOne] t-hpl [zero,negOne,negOne] t-
      hpl [negOne,zero,negOne] t := by
  have h := hpl_mul_hpl [zero] [negOne,negOne] ht
  simp [shuffle,shuffleAux,hpl_zero] at h
  linear_combination -h

end QED.ThreeLoopD
