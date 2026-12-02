/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPLBasic
public import Mathlib.Topology.Order.Basic
import QED.Polylog.HPLLowWeight
import QED.Polylog.ExtraIntegrals

/-!
# Weighted endpoint limits for the lower angular reduction

The two dilogarithmic endpoint remainders dominate the singular
harmonic logarithm. These limits finish the normalization of the
ordinary HPL candidates at one.
-/

public section

open Set Real Filter Topology QED.Polylog QED.Polylog.HPL
open QED.Polylog.HPL.Letter

namespace QED.ThreeLoopD

theorem tendsto_i2P2Ul_H1_H01_remainder :
    Tendsto (fun t => hpl [one] t*(hpl [zero,one] t-π^2/6)) (𝓝[<] 1) (𝓝 0) := by
  have h := tendsto_log_one_sub_mul_Li₂_sub_one.neg
  rw [neg_zero] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  rw [hpl_one ht,hpl_zero_one ht,Li_two,neg_mul]

theorem tendsto_i2P2Ul_H1_H0m_remainder :
    Tendsto (fun t => hpl [one] t*(2*hpl [zero,negOne] t-π^2/6)) (𝓝[<] 1) (𝓝 0) := by
  have h := tendsto_log_one_sub_mul_Li₂_neg_add_one.const_mul 2
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  rw [hpl_one ht,hpl_zero_negOne ht,Li_two]
  ring

end QED.ThreeLoopD
