/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlLowPrimitive
public import QED.Polylog.Zeta5
import QED.ThreeLoopD.SetDMastersI2P2UlEndpointAux
import QED.Polylog.HPLRegular
import QED.Polylog.HPLValues
import QED.Polylog.HPLValues3
import QED.Polylog.HPLValues4
import QED.Polylog.HPLValues5
import QED.Polylog.HPLValuesAlt4
import QED.Polylog.HPLValuesAlt5A
import QED.Polylog.HPLValuesAlt5B
import QED.Polylog.HPLValuesAlt5C
import QED.Polylog.HPLValuesAlt5D

/-!
# Upper endpoint of the low-branch primitive

A regular logarithm or a factor of the distance to one
dominates every power of the singular logarithm.
-/

public section

open Set Real Filter Topology QED.Polylog QED.Polylog.HPL
open QED.Polylog.HPL.Letter

namespace QED.ThreeLoopD

private theorem tendsto_lowH1_pow_mul_one_sub (n : ℕ) :
    Tendsto (fun t => hpl [one] t ^ n * (1-t)) (𝓝[<] 1) (𝓝 0) := by
  have h := (tendsto_i2P2Ul_H1_pow_mul_log n).norm
  rw [norm_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (sub_nonneg.mpr ht.2.le), abs_of_nonpos (log_nonpos ht.1.le ht.2.le)]
  exact mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos ht.1]) (abs_nonneg _)

private theorem tendsto_i2P2Ul_lowPrim_Right0 (a b : ℝ) :
    Tendsto (fun t => ((1 / 2) * (((((((((((((((((-20) * (log t)) * (hpl [one] t)) + (((-4) * (log
    t)) * a)) + ((2 * (hpl [one] t)) * ((log t)) ^ 2)) + ((2 * t) * (a) ^ 2)) + ((4 * (log t)) *
    ((hpl [one] t)) ^ 2)) + ((4 * (hpl [one] t)) * a)) + ((8 * t) * ((log t)) ^ 3)) + ((48 * t) *
    ((log t)) ^ 2)) + ((((-20) * (log t)) * a) * t)) + ((((-4) * (log t)) * t) * ((hpl [one] t)) ^
    2)) + ((((-4) * (hpl [one] t)) * a) * t)) + ((((-3) * a) * t) * ((log t)) ^ 2)) + ((((-2) *
    (hpl [one] t)) * t) * ((log t)) ^ 2)) + (((2 * (log t)) * b) * t)) + (((20 * (log t)) * (hpl
    [one] t)) * t)))) (𝓝[<] 1) (𝓝 ((a) ^ 2)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hi := ht.inv₀ one_ne_zero
  have hL := tendsto_log_one
  have hC0 :=
    ((((((((((((((hL.pow 3).mul ht).const_mul (4)).add ((((tendsto_i2P2Ul_H1_pow_mul_log 1).mul
    (hL.pow 1)).mul ht).const_mul ((-1)))).add (((tendsto_i2P2Ul_H1_pow_mul_log 1).mul (hL.pow
    1)).const_mul (1))).add (((hL.pow 2).mul ht).const_mul (((-3 / 2) * ((-16) + a))))).add
    (((tendsto_i2P2Ul_H1_pow_mul_log 2).mul ht).const_mul ((-2)))).add
    ((tendsto_i2P2Ul_H1_pow_mul_log 2).const_mul (2))).add (((tendsto_i2P2Ul_H1_pow_mul_log 1).mul
    ht).const_mul (10))).add ((tendsto_i2P2Ul_H1_pow_mul_log 1).const_mul ((-10)))).add (((hL.pow
    1).mul ht).const_mul ((b + ((-10) * a))))).add ((hL.pow 1).const_mul (((-2) * a)))).add
    ((tendsto_lowH1_pow_mul_one_sub 1).const_mul ((2 * a)))).add (ht.const_mul ((a) ^ 2)))
  have hk :=
    hC0
  have he := hk.congr (f₂ := fun t =>
    ((1 / 2) * (((((((((((((((((-20) * (log t)) * (hpl [one] t)) + (((-4) * (log t)) * a)) + ((2
    * (hpl [one] t)) * ((log t)) ^ 2)) + ((2 * t) * (a) ^ 2)) + ((4 * (log t)) * ((hpl [one] t))
    ^ 2)) + ((4 * (hpl [one] t)) * a)) + ((8 * t) * ((log t)) ^ 3)) + ((48 * t) * ((log t)) ^
    2)) + ((((-20) * (log t)) * a) * t)) + ((((-4) * (log t)) * t) * ((hpl [one] t)) ^ 2)) +
    ((((-4) * (hpl [one] t)) * a) * t)) + ((((-3) * a) * t) * ((log t)) ^ 2)) + ((((-2) * (hpl
    [one] t)) * t) * ((log t)) ^ 2)) + (((2 * (log t)) * b) * t)) + (((20 * (log t)) * (hpl
    [one] t)) * t)))) (by
    intro t
    ring)
  convert he using 2
  norm_num

private theorem tendsto_i2P2Ul_lowPrim_Right1 (a b : ℝ) :
    Tendsto (fun t => ((((-1) * (hpl [negOne] t)) * (t)⁻¹) * ((((((((((((((((((((((b + ((-10) *
    (hpl [one] t))) + ((-6) * a)) + (2 * ((hpl [one] t)) ^ 2)) + (b * (t) ^ 2)) + (((-8) * a) *
    (t) ^ 2)) + (((-6) * a) * t)) + (((-2) * (log t)) * a)) + (((-2) * ((hpl [one] t)) ^ 2) * (t)
    ^ 2)) + ((2 * t) * (a) ^ 2)) + ((4 * t) * ((log t)) ^ 3)) + ((4 * ((log t)) ^ 3) * (t) ^ 2)) +
    ((10 * (hpl [one] t)) * (t) ^ 2)) + ((37 * t) * ((log t)) ^ 2)) + ((37 * ((log t)) ^ 2) * (t)
    ^ 2)) + ((38 * (log t)) * t)) + ((38 * (log t)) * (t) ^ 2)) + ((((-14) * (log t)) * a) * t)) +
    ((((-10) * (log t)) * a) * (t) ^ 2)) + ((((-4) * (log t)) * (hpl [one] t)) * t)) + ((((-3) *
    a) * t) * ((log t)) ^ 2)) + (((2 * (log t)) * b) * t)) + (((4 * (log t)) * (hpl [one] t)) *
    (t) ^ 2)))) (𝓝[<] 1) (𝓝 ((((-2) * (hpl [negOne] 1)) * ((b + (a) ^ 2) + ((-10) * a))))) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hi := ht.inv₀ one_ne_zero
  have hL := tendsto_log_one
  have hm := tendsto_hpl_of_head_ne_one (u := [negOne]) (by decide)
  have hC1 :=
    (((((((((((((((((((hL.pow 3).mul ht).const_mul ((-4))).add ((hL.pow 3).const_mul ((-4)))).add
    (((hL.pow 2).mul ht).const_mul ((-37)))).add ((hL.pow 2).const_mul (((-37) + (3 * a))))).add
    (((tendsto_i2P2Ul_H1_pow_mul_log 1).mul ht).const_mul ((-4)))).add
    ((tendsto_i2P2Ul_H1_pow_mul_log 1).const_mul (4))).add (((hL.pow 1).mul ht).const_mul ((2 *
    ((-19) + (5 * a)))))).add ((hL.pow 1).const_mul ((2 * (((-19) + ((-1) * b)) + (7 * a)))))).add
    (((hL.pow 1).mul hi).const_mul ((2 * a)))).add ((tendsto_lowH1_pow_mul_one_sub 2).const_mul
    ((-2)))).add (((tendsto_lowH1_pow_mul_one_sub 2).mul hi).const_mul ((-2)))).add
    ((tendsto_lowH1_pow_mul_one_sub 1).const_mul (10))).add (((tendsto_lowH1_pow_mul_one_sub
    1).mul hi).const_mul (10))).add (ht.const_mul ((((-1) * b) + (8 * a))))).add
    ((tendsto_const_nhds (x := (1 : ℝ))).const_mul ((((-2) * a) * ((-3) + a))))).add (hi.const_mul
    ((((-1) * b) + (6 * a))))).mul hm)
  have hk :=
    hC1
  have he := hk.congr' (f₂ := fun t =>
    ((((-1) * (hpl [negOne] t)) * (t)⁻¹) * ((((((((((((((((((((((b + ((-10) * (hpl [one] t))) +
    ((-6) * a)) + (2 * ((hpl [one] t)) ^ 2)) + (b * (t) ^ 2)) + (((-8) * a) * (t) ^ 2)) + (((-6)
    * a) * t)) + (((-2) * (log t)) * a)) + (((-2) * ((hpl [one] t)) ^ 2) * (t) ^ 2)) + ((2 * t)
    * (a) ^ 2)) + ((4 * t) * ((log t)) ^ 3)) + ((4 * ((log t)) ^ 3) * (t) ^ 2)) + ((10 * (hpl
    [one] t)) * (t) ^ 2)) + ((37 * t) * ((log t)) ^ 2)) + ((37 * ((log t)) ^ 2) * (t) ^ 2)) +
    ((38 * (log t)) * t)) + ((38 * (log t)) * (t) ^ 2)) + ((((-14) * (log t)) * a) * t)) +
    ((((-10) * (log t)) * a) * (t) ^ 2)) + ((((-4) * (log t)) * (hpl [one] t)) * t)) + ((((-3) *
    a) * t) * ((log t)) ^ 2)) + (((2 * (log t)) * b) * t)) + (((4 * (log t)) * (hpl [one] t)) *
    (t) ^ 2)))) (by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht0
    field_simp [ht0.1.ne']
    ring)
  convert he using 2
  norm_num
  ring

private theorem tendsto_i2P2Ul_lowPrim_Right2 (a _b : ℝ) :
    Tendsto (fun t => ((hpl [zero, one] t) * (((((-2) * (log t)) + (t * ((log t)) ^ 2)) + (((-8) *
    (log t)) * t)) + ((2 * a) * t))) + (((hpl [zero, negOne] t) * (t)⁻¹) * (((((((((((a + (2 *
    (hpl [one] t))) + (56 * t)) + (((-7) * a) * (t) ^ 2)) + (((-4) * (hpl [one] t)) * t)) + (((-4)
    * a) * t)) + ((2 * (hpl [one] t)) * (t) ^ 2)) + ((6 * t) * ((log t)) ^ 2)) + ((9 * ((log t)) ^
    2) * (t) ^ 2)) + ((32 * (log t)) * (t) ^ 2)) + ((58 * (log t)) * t)) + ((((-2) * (log t)) * a)
    * t)))) (𝓝[<] 1) (𝓝 ((2 * (((28 * (hpl [zero, negOne] 1)) + ((hpl [zero, one] 1) * a)) +
    (((-5) * (hpl [zero, negOne] 1)) * a))))) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hi := ht.inv₀ one_ne_zero
  have hL := tendsto_log_one
  have h01 := tendsto_hpl_of_head_ne_one (u := [zero, one]) (by decide)
  have h0m := tendsto_hpl_of_head_ne_one (u := [zero, negOne]) (by decide)
  have hC2 :=
    (((((((hL.pow 2).mul ht).const_mul (1)).add (((hL.pow 1).mul ht).const_mul ((-8)))).add
    ((hL.pow 1).const_mul ((-2)))).add (ht.const_mul ((2 * a)))).mul h01)
  have hC3 :=
    ((((((((((((hL.pow 2).mul ht).const_mul (9)).add ((hL.pow 2).const_mul (6))).add (((hL.pow
    1).mul ht).const_mul (32))).add ((hL.pow 1).const_mul (((-2) * ((-29) + a))))).add
    ((tendsto_lowH1_pow_mul_one_sub 1).const_mul ((-2)))).add (((tendsto_lowH1_pow_mul_one_sub
    1).mul hi).const_mul (2))).add (ht.const_mul (((-7) * a)))).add ((tendsto_const_nhds (x := (1
    : ℝ))).const_mul (((-4) * ((-14) + a))))).add (hi.const_mul (a))).mul h0m)
  have hk :=
    (hC2.add hC3)
  have he := hk.congr' (f₂ := fun t =>
    ((hpl [zero, one] t) * (((((-2) * (log t)) + (t * ((log t)) ^ 2)) + (((-8) * (log t)) * t))
    + ((2 * a) * t))) + (((hpl [zero, negOne] t) * (t)⁻¹) * (((((((((((a + (2 * (hpl [one] t)))
    + (56 * t)) + (((-7) * a) * (t) ^ 2)) + (((-4) * (hpl [one] t)) * t)) + (((-4) * a) * t)) +
    ((2 * (hpl [one] t)) * (t) ^ 2)) + ((6 * t) * ((log t)) ^ 2)) + ((9 * ((log t)) ^ 2) * (t) ^
    2)) + ((32 * (log t)) * (t) ^ 2)) + ((58 * (log t)) * t)) + ((((-2) * (log t)) * a) * t))))
    (by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht0
    field_simp [ht0.1.ne']
    ring)
  convert he using 2
  norm_num
  ring

private theorem tendsto_i2P2Ul_lowPrim_Right3 (a b : ℝ) :
    Tendsto (fun t => (((-8) * (hpl [negOne, one] t)) * (log t)) + (((4 * (hpl [negOne, negOne]
    t)) * (t)⁻¹) * ((((((((((((((((-7) + ((-2) * (hpl [one] t))) + ((-2) * a)) + (3 * ((log t)) ^
    2)) + (7 * (t) ^ 2)) + (8 * (log t))) + (b * t)) + (((-5) * a) * t)) + (((-2) * a) * (t) ^ 2))
    + ((2 * (hpl [one] t)) * (t) ^ 2)) + ((2 * t) * ((log t)) ^ 3)) + ((7 * ((log t)) ^ 2) * (t) ^
    2)) + ((13 * t) * ((log t)) ^ 2)) + ((19 * (log t)) * t)) + ((19 * (log t)) * (t) ^ 2)) +
    ((((-6) * (log t)) * a) * t))) + (2 * (hpl [zero, zero, one] t)) + (((-2) * (hpl [zero, zero,
    negOne] t)) * (((27 + ((-2) * a)) + (8 * (log t))) + ((4 * (log t)) * t)))) (𝓝[<] 1) (𝓝 ((2 *
    (((((hpl [zero, zero, one] 1) + ((-27) * (hpl [zero, zero, negOne] 1))) + (((-18) * (hpl
    [negOne, negOne] 1)) * a)) + ((2 * (hpl [zero, zero, negOne] 1)) * a)) + ((2 * (hpl [negOne,
    negOne] 1)) * b))))) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hi := ht.inv₀ one_ne_zero
  have hL := tendsto_log_one
  have hm1 := tendsto_hpl_of_head_ne_one (u := [negOne, one]) (by decide)
  have hmm := tendsto_hpl_of_head_ne_one (u := [negOne, negOne]) (by decide)
  have h001 := tendsto_hpl_of_head_ne_one (u := [zero, zero, one]) (by decide)
  have h00m := tendsto_hpl_of_head_ne_one (u := [zero, zero, negOne]) (by decide)
  have hC4 :=
    (((hL.pow 1).const_mul ((-8))).mul hm1)
  have hC5 :=
    ((((((((((((((hL.pow 3).const_mul (8)).add (((hL.pow 2).mul ht).const_mul (28))).add ((hL.pow
    2).const_mul (52))).add (((hL.pow 2).mul hi).const_mul (12))).add (((hL.pow 1).mul
    ht).const_mul (76))).add ((hL.pow 1).const_mul (((-4) * ((-19) + (6 * a)))))).add (((hL.pow
    1).mul hi).const_mul (32))).add ((tendsto_lowH1_pow_mul_one_sub 1).const_mul ((-8)))).add
    (((tendsto_lowH1_pow_mul_one_sub 1).mul hi).const_mul ((-8)))).add (ht.const_mul (((-4) *
    ((-7) + (2 * a)))))).add ((tendsto_const_nhds (x := (1 : ℝ))).const_mul (((-4) * (((-1) * b) +
    (5 * a)))))).add (hi.const_mul (((-4) * (7 + (2 * a)))))).mul hmm)
  have hC6 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul (2)).mul h001)
  have hC7 :=
    ((((((hL.pow 1).mul ht).const_mul ((-8))).add ((hL.pow 1).const_mul ((-16)))).add
    ((tendsto_const_nhds (x := (1 : ℝ))).const_mul ((2 * ((-27) + (2 * a)))))).mul h00m)
  have hk :=
    (((hC4.add hC5).add hC6).add hC7)
  have he := hk.congr' (f₂ := fun t =>
    (((-8) * (hpl [negOne, one] t)) * (log t)) + (((4 * (hpl [negOne, negOne] t)) * (t)⁻¹) *
    ((((((((((((((((-7) + ((-2) * (hpl [one] t))) + ((-2) * a)) + (3 * ((log t)) ^ 2)) + (7 *
    (t) ^ 2)) + (8 * (log t))) + (b * t)) + (((-5) * a) * t)) + (((-2) * a) * (t) ^ 2)) + ((2 *
    (hpl [one] t)) * (t) ^ 2)) + ((2 * t) * ((log t)) ^ 3)) + ((7 * ((log t)) ^ 2) * (t) ^ 2)) +
    ((13 * t) * ((log t)) ^ 2)) + ((19 * (log t)) * t)) + ((19 * (log t)) * (t) ^ 2)) + ((((-6)
    * (log t)) * a) * t))) + (2 * (hpl [zero, zero, one] t)) + (((-2) * (hpl [zero, zero,
    negOne] t)) * (((27 + ((-2) * a)) + (8 * (log t))) + ((4 * (log t)) * t)))) (by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht0
    field_simp [ht0.1.ne']
    ring)
  convert he using 2
  norm_num
  ring

private theorem tendsto_i2P2Ul_lowPrim_Right4 (a _b : ℝ) :
    Tendsto (fun t => (((4 * (hpl [zero, one, one] t)) * (log t)) * t) + (((4 * (hpl [zero, one,
    negOne] t)) * (t)⁻¹) * (((2 + (2 * (t) ^ 2)) + (3 * t)) + ((log t) * (t) ^ 2))) + (((4 * (hpl
    [zero, negOne, one] t)) * (t)⁻¹) * (((2 + (2 * (t) ^ 2)) + (5 * t)) + ((log t) * (t) ^ 2))) +
    ((((-4) * (hpl [zero, negOne, negOne] t)) * (t)⁻¹) * ((((((15 + (4 * (log t))) + (15 * (t) ^
    2)) + (26 * t)) + (((-2) * a) * t)) + ((6 * (log t)) * t)) + ((15 * (log t)) * (t) ^ 2))) +
    (((2 * (hpl [negOne, zero, one] t)) * (t)⁻¹) * ((((4 + (4 * (t) ^ 2)) + (((-1) * t) * ((log
    t)) ^ 2)) + (((-2) * a) * t)) + ((6 * (log t)) * t))) + ((((-2) * (hpl [negOne, zero, negOne]
    t)) * (t)⁻¹) * (((((((15 + (4 * (log t))) + (6 * t)) + (15 * (t) ^ 2)) + (((-6) * a) * t)) +
    ((9 * t) * ((log t)) ^ 2)) + ((12 * (log t)) * (t) ^ 2)) + ((22 * (log t)) * t)))) (𝓝[<] 1) (𝓝
    ((4 * (((((((((-56) * (hpl [zero, negOne, negOne] 1)) + ((-18) * (hpl [negOne, zero, negOne]
    1))) + (4 * (hpl [negOne, zero, one] 1))) + (7 * (hpl [zero, one, negOne] 1))) + (9 * (hpl
    [zero, negOne, one] 1))) + (((-1) * (hpl [negOne, zero, one] 1)) * a)) + ((2 * (hpl [zero,
    negOne, negOne] 1)) * a)) + ((3 * (hpl [negOne, zero, negOne] 1)) * a))))) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hi := ht.inv₀ one_ne_zero
  have hL := tendsto_log_one
  have h011 := tendsto_hpl_of_head_ne_one (u := [zero, one, one]) (by decide)
  have h01m := tendsto_hpl_of_head_ne_one (u := [zero, one, negOne]) (by decide)
  have h0m1 := tendsto_hpl_of_head_ne_one (u := [zero, negOne, one]) (by decide)
  have h0mm := tendsto_hpl_of_head_ne_one (u := [zero, negOne, negOne]) (by decide)
  have hm01 := tendsto_hpl_of_head_ne_one (u := [negOne, zero, one]) (by decide)
  have hm0m := tendsto_hpl_of_head_ne_one (u := [negOne, zero, negOne]) (by decide)
  have hC8 :=
    ((((hL.pow 1).mul ht).const_mul (4)).mul h011)
  have hC9 :=
    (((((((hL.pow 1).mul ht).const_mul (4)).add (ht.const_mul (8))).add ((tendsto_const_nhds (x :=
    (1 : ℝ))).const_mul (12))).add (hi.const_mul (8))).mul h01m)
  have hC10 :=
    (((((((hL.pow 1).mul ht).const_mul (4)).add (ht.const_mul (8))).add ((tendsto_const_nhds (x :=
    (1 : ℝ))).const_mul (20))).add (hi.const_mul (8))).mul h0m1)
  have hC11 :=
    (((((((((hL.pow 1).mul ht).const_mul ((-60))).add ((hL.pow 1).const_mul ((-24)))).add
    (((hL.pow 1).mul hi).const_mul ((-16)))).add (ht.const_mul ((-60)))).add ((tendsto_const_nhds
    (x := (1 : ℝ))).const_mul ((8 * ((-13) + a))))).add (hi.const_mul ((-60)))).mul h0mm)
  have hC12 :=
    (((((((hL.pow 2).const_mul ((-2))).add ((hL.pow 1).const_mul (12))).add (ht.const_mul
    (8))).add ((tendsto_const_nhds (x := (1 : ℝ))).const_mul (((-4) * a)))).add (hi.const_mul
    (8))).mul hm01)
  have hC13 :=
    (((((((((hL.pow 2).const_mul ((-18))).add (((hL.pow 1).mul ht).const_mul ((-24)))).add
    ((hL.pow 1).const_mul ((-44)))).add (((hL.pow 1).mul hi).const_mul ((-8)))).add (ht.const_mul
    ((-30)))).add ((tendsto_const_nhds (x := (1 : ℝ))).const_mul ((12 * ((-1) + a))))).add
    (hi.const_mul ((-30)))).mul hm0m)
  have hk :=
    (((((hC8.add hC9).add hC10).add hC11).add hC12).add hC13)
  have he := hk.congr' (f₂ := fun t =>
    (((4 * (hpl [zero, one, one] t)) * (log t)) * t) + (((4 * (hpl [zero, one, negOne] t)) *
    (t)⁻¹) * (((2 + (2 * (t) ^ 2)) + (3 * t)) + ((log t) * (t) ^ 2))) + (((4 * (hpl [zero,
    negOne, one] t)) * (t)⁻¹) * (((2 + (2 * (t) ^ 2)) + (5 * t)) + ((log t) * (t) ^ 2))) +
    ((((-4) * (hpl [zero, negOne, negOne] t)) * (t)⁻¹) * ((((((15 + (4 * (log t))) + (15 * (t) ^
    2)) + (26 * t)) + (((-2) * a) * t)) + ((6 * (log t)) * t)) + ((15 * (log t)) * (t) ^ 2))) +
    (((2 * (hpl [negOne, zero, one] t)) * (t)⁻¹) * ((((4 + (4 * (t) ^ 2)) + (((-1) * t) * ((log
    t)) ^ 2)) + (((-2) * a) * t)) + ((6 * (log t)) * t))) + ((((-2) * (hpl [negOne, zero,
    negOne] t)) * (t)⁻¹) * (((((((15 + (4 * (log t))) + (6 * t)) + (15 * (t) ^ 2)) + (((-6) * a)
    * t)) + ((9 * t) * ((log t)) ^ 2)) + ((12 * (log t)) * (t) ^ 2)) + ((22 * (log t)) * t))))
    (by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht0
    field_simp [ht0.1.ne']
    ring)
  convert he using 2
  norm_num
  ring

private theorem tendsto_i2P2Ul_lowPrim_Right5 (a _b : ℝ) :
    Tendsto (fun t => ((((-4) * (hpl [negOne, negOne, negOne] t)) * (t)⁻¹) * (((((((-9) + (9 * (t)
    ^ 2)) + (12 * (log t))) + (((-8) * a) * t)) + ((12 * (log t)) * (t) ^ 2)) + ((20 * t) * ((log
    t)) ^ 2)) + ((40 * (log t)) * t))) + (16 * (hpl [zero, zero, zero, negOne] t)) + ((((-4) *
    (hpl [zero, zero, one, negOne] t)) * (t)⁻¹) * (((-1) + (t) ^ 2) + ((-3) * t))) + ((((-4) *
    (hpl [zero, zero, negOne, one] t)) * (t)⁻¹) * (((-1) + (t) ^ 2) + ((-3) * t))) + (((8 * (hpl
    [zero, zero, negOne, negOne] t)) * (t)⁻¹) * ((((-1) + ((-8) * t)) + (5 * (t) ^ 2)) + (((-4) *
    (log t)) * t))) + (((((-2) * (hpl [zero, one, zero, negOne] t)) * (t)⁻¹) * (1 + t)) * ((-1) +
    t))) (𝓝[<] 1) (𝓝 ((4 * ((((((-8) * (hpl [zero, zero, negOne, negOne] 1)) + (3 * (hpl [zero,
    zero, one, negOne] 1))) + (3 * (hpl [zero, zero, negOne, one] 1))) + (4 * (hpl [zero, zero,
    zero, negOne] 1))) + ((8 * (hpl [negOne, negOne, negOne] 1)) * a))))) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hi := ht.inv₀ one_ne_zero
  have hL := tendsto_log_one
  have hmmm := tendsto_hpl_of_head_ne_one (u := [negOne, negOne, negOne]) (by decide)
  have h000m := tendsto_hpl_of_head_ne_one (u := [zero, zero, zero, negOne]) (by decide)
  have h001m := tendsto_hpl_of_head_ne_one (u := [zero, zero, one, negOne]) (by decide)
  have h00m1 := tendsto_hpl_of_head_ne_one (u := [zero, zero, negOne, one]) (by decide)
  have h00mm := tendsto_hpl_of_head_ne_one (u := [zero, zero, negOne, negOne]) (by decide)
  have h010m := tendsto_hpl_of_head_ne_one (u := [zero, one, zero, negOne]) (by decide)
  have hC14 :=
    (((((((((hL.pow 2).const_mul ((-80))).add (((hL.pow 1).mul ht).const_mul ((-48)))).add
    ((hL.pow 1).const_mul ((-160)))).add (((hL.pow 1).mul hi).const_mul ((-48)))).add
    (ht.const_mul ((-36)))).add ((tendsto_const_nhds (x := (1 : ℝ))).const_mul ((32 * a)))).add
    (hi.const_mul (36))).mul hmmm)
  have hC15 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul (16)).mul h000m)
  have hC16 :=
    ((((ht.const_mul ((-4))).add ((tendsto_const_nhds (x := (1 : ℝ))).const_mul (12))).add
    (hi.const_mul (4))).mul h001m)
  have hC17 :=
    ((((ht.const_mul ((-4))).add ((tendsto_const_nhds (x := (1 : ℝ))).const_mul (12))).add
    (hi.const_mul (4))).mul h00m1)
  have hC18 :=
    ((((((hL.pow 1).const_mul ((-32))).add (ht.const_mul (40))).add ((tendsto_const_nhds (x := (1
    : ℝ))).const_mul ((-64)))).add (hi.const_mul ((-8)))).mul h00mm)
  have hC19 :=
    (((ht.const_mul ((-2))).add (hi.const_mul (2))).mul h010m)
  have hk :=
    (((((hC14.add hC15).add hC16).add hC17).add hC18).add hC19)
  have he := hk.congr' (f₂ := fun t =>
    ((((-4) * (hpl [negOne, negOne, negOne] t)) * (t)⁻¹) * (((((((-9) + (9 * (t) ^ 2)) + (12 *
    (log t))) + (((-8) * a) * t)) + ((12 * (log t)) * (t) ^ 2)) + ((20 * t) * ((log t)) ^ 2)) +
    ((40 * (log t)) * t))) + (16 * (hpl [zero, zero, zero, negOne] t)) + ((((-4) * (hpl [zero,
    zero, one, negOne] t)) * (t)⁻¹) * (((-1) + (t) ^ 2) + ((-3) * t))) + ((((-4) * (hpl [zero,
    zero, negOne, one] t)) * (t)⁻¹) * (((-1) + (t) ^ 2) + ((-3) * t))) + (((8 * (hpl [zero,
    zero, negOne, negOne] t)) * (t)⁻¹) * ((((-1) + ((-8) * t)) + (5 * (t) ^ 2)) + (((-4) * (log
    t)) * t))) + (((((-2) * (hpl [zero, one, zero, negOne] t)) * (t)⁻¹) * (1 + t)) * ((-1) +
    t))) (by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht0
    field_simp [ht0.1.ne']
    ring)
  convert he using 2
  norm_num
  ring

private theorem tendsto_i2P2Ul_lowPrim_Right6 (_a _b : ℝ) :
    Tendsto (fun t => ((((-4) * (hpl [zero, one, one, negOne] t)) * (t)⁻¹) * (1 + (t) ^ 2)) +
    ((((-4) * (hpl [zero, one, negOne, one] t)) * (t)⁻¹) * (1 + (t) ^ 2)) + ((((-8) * (hpl [zero,
    one, negOne, negOne] t)) * (t)⁻¹) * (1 + (t) ^ 2)) + ((((-2) * (hpl [zero, negOne, zero, one]
    t)) * (t)⁻¹) * (((-1) + (t) ^ 2) + (((-2) * (log t)) * t))) + (((4 * (hpl [zero, negOne, zero,
    negOne] t)) * (t)⁻¹) * (((-1) + (5 * (t) ^ 2)) + ((5 * (log t)) * t))) + ((((-4) * (hpl [zero,
    negOne, one, one] t)) * (t)⁻¹) * (1 + (t) ^ 2))) (𝓝[<] 1) (𝓝 (((-8) * (((((hpl [zero, one,
    one, negOne] 1) + (hpl [zero, one, negOne, one] 1)) + (hpl [zero, negOne, one, one] 1)) +
    ((-2) * (hpl [zero, negOne, zero, negOne] 1))) + (2 * (hpl [zero, one, negOne, negOne] 1))))))
    := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hi := ht.inv₀ one_ne_zero
  have hL := tendsto_log_one
  have h011m := tendsto_hpl_of_head_ne_one (u := [zero, one, one, negOne]) (by decide)
  have h01m1 := tendsto_hpl_of_head_ne_one (u := [zero, one, negOne, one]) (by decide)
  have h01mm := tendsto_hpl_of_head_ne_one (u := [zero, one, negOne, negOne]) (by decide)
  have h0m01 := tendsto_hpl_of_head_ne_one (u := [zero, negOne, zero, one]) (by decide)
  have h0m0m := tendsto_hpl_of_head_ne_one (u := [zero, negOne, zero, negOne]) (by decide)
  have h0m11 := tendsto_hpl_of_head_ne_one (u := [zero, negOne, one, one]) (by decide)
  have hC20 :=
    (((ht.const_mul ((-4))).add (hi.const_mul ((-4)))).mul h011m)
  have hC21 :=
    (((ht.const_mul ((-4))).add (hi.const_mul ((-4)))).mul h01m1)
  have hC22 :=
    (((ht.const_mul ((-8))).add (hi.const_mul ((-8)))).mul h01mm)
  have hC23 :=
    (((((hL.pow 1).const_mul (4)).add (ht.const_mul ((-2)))).add (hi.const_mul (2))).mul h0m01)
  have hC24 :=
    (((((hL.pow 1).const_mul (20)).add (ht.const_mul (20))).add (hi.const_mul ((-4)))).mul h0m0m)
  have hC25 :=
    (((ht.const_mul ((-4))).add (hi.const_mul ((-4)))).mul h0m11)
  have hk :=
    (((((hC20.add hC21).add hC22).add hC23).add hC24).add hC25)
  have he := hk.congr' (f₂ := fun t =>
    ((((-4) * (hpl [zero, one, one, negOne] t)) * (t)⁻¹) * (1 + (t) ^ 2)) + ((((-4) * (hpl
    [zero, one, negOne, one] t)) * (t)⁻¹) * (1 + (t) ^ 2)) + ((((-8) * (hpl [zero, one, negOne,
    negOne] t)) * (t)⁻¹) * (1 + (t) ^ 2)) + ((((-2) * (hpl [zero, negOne, zero, one] t)) *
    (t)⁻¹) * (((-1) + (t) ^ 2) + (((-2) * (log t)) * t))) + (((4 * (hpl [zero, negOne, zero,
    negOne] t)) * (t)⁻¹) * (((-1) + (5 * (t) ^ 2)) + ((5 * (log t)) * t))) + ((((-4) * (hpl
    [zero, negOne, one, one] t)) * (t)⁻¹) * (1 + (t) ^ 2))) (by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht0
    field_simp [ht0.1.ne']
    ring)
  convert he using 2
  norm_num
  ring

private theorem tendsto_i2P2Ul_lowPrim_Right7 (_a _b : ℝ) :
    Tendsto (fun t => ((((-8) * (hpl [zero, negOne, one, negOne] t)) * (t)⁻¹) * (1 + (t) ^ 2)) +
    ((((-8) * (hpl [zero, negOne, negOne, one] t)) * (t)⁻¹) * (1 + (t) ^ 2)) + (((4 * (hpl [zero,
    negOne, negOne, negOne] t)) * (t)⁻¹) * (((21 + (21 * (t) ^ 2)) + (40 * t)) + ((16 * (log t)) *
    t))) + (((8 * (hpl [negOne, zero, zero, negOne] t)) * (t)⁻¹) * ((1 + (t) ^ 2) + ((2 * (log t))
    * t))) + ((((-4) * (hpl [negOne, zero, one, one] t)) * (t)⁻¹) * ((1 + (t) ^ 2) + ((2 * (log
    t)) * t))) + ((((-4) * (hpl [negOne, zero, one, negOne] t)) * (t)⁻¹) * (((1 + (t) ^ 2) + (6 *
    t)) + ((2 * (log t)) * t)))) (𝓝[<] 1) (𝓝 (((-8) * ((((((hpl [negOne, zero, one, one] 1) +
    ((-41) * (hpl [zero, negOne, negOne, negOne] 1))) + ((-2) * (hpl [negOne, zero, zero, negOne]
    1))) + (2 * (hpl [zero, negOne, one, negOne] 1))) + (2 * (hpl [zero, negOne, negOne, one] 1)))
    + (4 * (hpl [negOne, zero, one, negOne] 1)))))) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hi := ht.inv₀ one_ne_zero
  have hL := tendsto_log_one
  have h0m1m := tendsto_hpl_of_head_ne_one (u := [zero, negOne, one, negOne]) (by decide)
  have h0mm1 := tendsto_hpl_of_head_ne_one (u := [zero, negOne, negOne, one]) (by decide)
  have h0mmm := tendsto_hpl_of_head_ne_one (u := [zero, negOne, negOne, negOne]) (by decide)
  have hm00m := tendsto_hpl_of_head_ne_one (u := [negOne, zero, zero, negOne]) (by decide)
  have hm011 := tendsto_hpl_of_head_ne_one (u := [negOne, zero, one, one]) (by decide)
  have hm01m := tendsto_hpl_of_head_ne_one (u := [negOne, zero, one, negOne]) (by decide)
  have hC26 :=
    (((ht.const_mul ((-8))).add (hi.const_mul ((-8)))).mul h0m1m)
  have hC27 :=
    (((ht.const_mul ((-8))).add (hi.const_mul ((-8)))).mul h0mm1)
  have hC28 :=
    ((((((hL.pow 1).const_mul (64)).add (ht.const_mul (84))).add ((tendsto_const_nhds (x := (1 :
    ℝ))).const_mul (160))).add (hi.const_mul (84))).mul h0mmm)
  have hC29 :=
    (((((hL.pow 1).const_mul (16)).add (ht.const_mul (8))).add (hi.const_mul (8))).mul hm00m)
  have hC30 :=
    (((((hL.pow 1).const_mul ((-8))).add (ht.const_mul ((-4)))).add (hi.const_mul ((-4)))).mul
    hm011)
  have hC31 :=
    ((((((hL.pow 1).const_mul ((-8))).add (ht.const_mul ((-4)))).add ((tendsto_const_nhds (x := (1
    : ℝ))).const_mul ((-24)))).add (hi.const_mul ((-4)))).mul hm01m)
  have hk :=
    (((((hC26.add hC27).add hC28).add hC29).add hC30).add hC31)
  have he := hk.congr' (f₂ := fun t =>
    ((((-8) * (hpl [zero, negOne, one, negOne] t)) * (t)⁻¹) * (1 + (t) ^ 2)) + ((((-8) * (hpl
    [zero, negOne, negOne, one] t)) * (t)⁻¹) * (1 + (t) ^ 2)) + (((4 * (hpl [zero, negOne,
    negOne, negOne] t)) * (t)⁻¹) * (((21 + (21 * (t) ^ 2)) + (40 * t)) + ((16 * (log t)) * t)))
    + (((8 * (hpl [negOne, zero, zero, negOne] t)) * (t)⁻¹) * ((1 + (t) ^ 2) + ((2 * (log t)) *
    t))) + ((((-4) * (hpl [negOne, zero, one, one] t)) * (t)⁻¹) * ((1 + (t) ^ 2) + ((2 * (log
    t)) * t))) + ((((-4) * (hpl [negOne, zero, one, negOne] t)) * (t)⁻¹) * (((1 + (t) ^ 2) + (6
    * t)) + ((2 * (log t)) * t)))) (by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht0
    field_simp [ht0.1.ne']
    ring)
  convert he using 2
  norm_num
  ring

private theorem tendsto_i2P2Ul_lowPrim_Right8 (_a _b : ℝ) :
    Tendsto (fun t => ((((-4) * (hpl [negOne, zero, negOne, one] t)) * (t)⁻¹) * (((1 + (t) ^ 2) +
    (6 * t)) + ((2 * (log t)) * t))) + (((4 * (hpl [negOne, zero, negOne, negOne] t)) * (t)⁻¹) *
    (((11 + (11 * (t) ^ 2)) + (44 * t)) + ((38 * (log t)) * t))) + ((-24) * (hpl [negOne, negOne,
    zero, one] t)) + (((8 * (hpl [negOne, negOne, zero, negOne] t)) * (t)⁻¹) * (((2 + (2 * (t) ^
    2)) + (11 * t)) + ((8 * (log t)) * t))) + ((192 * (hpl [negOne, negOne, negOne, negOne] t)) *
    (log t)) + (8 * (hpl [zero, zero, zero, one, negOne] t))) (𝓝[<] 1) (𝓝 ((8 * (((((hpl [zero,
    zero, zero, one, negOne] 1) + ((-4) * (hpl [negOne, zero, negOne, one] 1))) + ((-3) * (hpl
    [negOne, negOne, zero, one] 1))) + (15 * (hpl [negOne, negOne, zero, negOne] 1))) + (33 * (hpl
    [negOne, zero, negOne, negOne] 1)))))) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hi := ht.inv₀ one_ne_zero
  have hL := tendsto_log_one
  have hm0m1 := tendsto_hpl_of_head_ne_one (u := [negOne, zero, negOne, one]) (by decide)
  have hm0mm := tendsto_hpl_of_head_ne_one (u := [negOne, zero, negOne, negOne]) (by decide)
  have hmm01 := tendsto_hpl_of_head_ne_one (u := [negOne, negOne, zero, one]) (by decide)
  have hmm0m := tendsto_hpl_of_head_ne_one (u := [negOne, negOne, zero, negOne]) (by decide)
  have hmmmm := tendsto_hpl_of_head_ne_one (u := [negOne, negOne, negOne, negOne]) (by decide)
  have h0001m := tendsto_hpl_of_head_ne_one (u := [zero, zero, zero, one, negOne]) (by decide)
  have hC32 :=
    ((((((hL.pow 1).const_mul ((-8))).add (ht.const_mul ((-4)))).add ((tendsto_const_nhds (x := (1
    : ℝ))).const_mul ((-24)))).add (hi.const_mul ((-4)))).mul hm0m1)
  have hC33 :=
    ((((((hL.pow 1).const_mul (152)).add (ht.const_mul (44))).add ((tendsto_const_nhds (x := (1 :
    ℝ))).const_mul (176))).add (hi.const_mul (44))).mul hm0mm)
  have hC34 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul ((-24))).mul hmm01)
  have hC35 :=
    ((((((hL.pow 1).const_mul (64)).add (ht.const_mul (16))).add ((tendsto_const_nhds (x := (1 :
    ℝ))).const_mul (88))).add (hi.const_mul (16))).mul hmm0m)
  have hC36 :=
    (((hL.pow 1).const_mul (192)).mul hmmmm)
  have hC37 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul (8)).mul h0001m)
  have hk :=
    (((((hC32.add hC33).add hC34).add hC35).add hC36).add hC37)
  have he := hk.congr' (f₂ := fun t =>
    ((((-4) * (hpl [negOne, zero, negOne, one] t)) * (t)⁻¹) * (((1 + (t) ^ 2) + (6 * t)) + ((2 *
    (log t)) * t))) + (((4 * (hpl [negOne, zero, negOne, negOne] t)) * (t)⁻¹) * (((11 + (11 *
    (t) ^ 2)) + (44 * t)) + ((38 * (log t)) * t))) + ((-24) * (hpl [negOne, negOne, zero, one]
    t)) + (((8 * (hpl [negOne, negOne, zero, negOne] t)) * (t)⁻¹) * (((2 + (2 * (t) ^ 2)) + (11
    * t)) + ((8 * (log t)) * t))) + ((192 * (hpl [negOne, negOne, negOne, negOne] t)) * (log t))
    + (8 * (hpl [zero, zero, zero, one, negOne] t))) (by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht0
    field_simp [ht0.1.ne']
    ring)
  convert he using 2
  norm_num
  ring

private theorem tendsto_i2P2Ul_lowPrim_Right9 (_a _b : ℝ) :
    Tendsto (fun t => (8 * (hpl [zero, zero, zero, negOne, one] t)) + (16 * (hpl [zero, zero,
    zero, negOne, negOne] t)) + (4 * (hpl [zero, zero, one, zero, negOne] t)) + ((-8) * (hpl
    [zero, zero, one, one, negOne] t)) + ((-8) * (hpl [zero, zero, one, negOne, one] t)) + ((-16)
    * (hpl [zero, zero, one, negOne, negOne] t))) (𝓝[<] 1) (𝓝 ((4 * ((((((hpl [zero, zero, one,
    zero, negOne] 1) + ((-4) * (hpl [zero, zero, one, negOne, negOne] 1))) + ((-2) * (hpl [zero,
    zero, one, one, negOne] 1))) + ((-2) * (hpl [zero, zero, one, negOne, one] 1))) + (2 * (hpl
    [zero, zero, zero, negOne, one] 1))) + (4 * (hpl [zero, zero, zero, negOne, negOne] 1))))))
    := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hi := ht.inv₀ one_ne_zero
  have hL := tendsto_log_one
  have h000m1 := tendsto_hpl_of_head_ne_one (u := [zero, zero, zero, negOne, one]) (by decide)
  have h000mm := tendsto_hpl_of_head_ne_one (u := [zero, zero, zero, negOne, negOne]) (by decide)
  have h0010m := tendsto_hpl_of_head_ne_one (u := [zero, zero, one, zero, negOne]) (by decide)
  have h0011m := tendsto_hpl_of_head_ne_one (u := [zero, zero, one, one, negOne]) (by decide)
  have h001m1 := tendsto_hpl_of_head_ne_one (u := [zero, zero, one, negOne, one]) (by decide)
  have h001mm := tendsto_hpl_of_head_ne_one (u := [zero, zero, one, negOne, negOne]) (by decide)
  have hC38 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul (8)).mul h000m1)
  have hC39 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul (16)).mul h000mm)
  have hC40 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul (4)).mul h0010m)
  have hC41 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul ((-8))).mul h0011m)
  have hC42 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul ((-8))).mul h001m1)
  have hC43 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul ((-16))).mul h001mm)
  have hk :=
    (((((hC38.add hC39).add hC40).add hC41).add hC42).add hC43)
  have he := hk.congr (f₂ := fun t =>
    (8 * (hpl [zero, zero, zero, negOne, one] t)) + (16 * (hpl [zero, zero, zero, negOne,
    negOne] t)) + (4 * (hpl [zero, zero, one, zero, negOne] t)) + ((-8) * (hpl [zero, zero, one,
    one, negOne] t)) + ((-8) * (hpl [zero, zero, one, negOne, one] t)) + ((-16) * (hpl [zero,
    zero, one, negOne, negOne] t))) (by
    intro t
    ring)
  convert he using 2
  norm_num
  ring

private theorem tendsto_i2P2Ul_lowPrim_Right10 (_a _b : ℝ) :
    Tendsto (fun t => ((-28) * (hpl [zero, zero, negOne, zero, negOne] t)) + ((-8) * (hpl [zero,
    zero, negOne, one, one] t)) + ((-16) * (hpl [zero, zero, negOne, one, negOne] t)) + ((-16) *
    (hpl [zero, zero, negOne, negOne, one] t)) + (104 * (hpl [zero, zero, negOne, negOne, negOne]
    t)) + ((-64) * (hpl [zero, negOne, zero, negOne, negOne] t))) (𝓝[<] 1) (𝓝 (((-4) * (((((((-26)
    * (hpl [zero, zero, negOne, negOne, negOne] 1)) + (2 * (hpl [zero, zero, negOne, one, one]
    1))) + (4 * (hpl [zero, zero, negOne, one, negOne] 1))) + (4 * (hpl [zero, zero, negOne,
    negOne, one] 1))) + (7 * (hpl [zero, zero, negOne, zero, negOne] 1))) + (16 * (hpl [zero,
    negOne, zero, negOne, negOne] 1)))))) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hi := ht.inv₀ one_ne_zero
  have hL := tendsto_log_one
  have h00m0m := tendsto_hpl_of_head_ne_one (u := [zero, zero, negOne, zero, negOne]) (by decide)
  have h00m11 := tendsto_hpl_of_head_ne_one (u := [zero, zero, negOne, one, one]) (by decide)
  have h00m1m := tendsto_hpl_of_head_ne_one (u := [zero, zero, negOne, one, negOne]) (by decide)
  have h00mm1 := tendsto_hpl_of_head_ne_one (u := [zero, zero, negOne, negOne, one]) (by decide)
  have h00mmm := tendsto_hpl_of_head_ne_one (u := [zero, zero, negOne, negOne, negOne]) (by
  decide)
  have h0m0mm := tendsto_hpl_of_head_ne_one (u := [zero, negOne, zero, negOne, negOne]) (by
  decide)
  have hC44 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul ((-28))).mul h00m0m)
  have hC45 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul ((-8))).mul h00m11)
  have hC46 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul ((-16))).mul h00m1m)
  have hC47 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul ((-16))).mul h00mm1)
  have hC48 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul (104)).mul h00mmm)
  have hC49 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul ((-64))).mul h0m0mm)
  have hk :=
    (((((hC44.add hC45).add hC46).add hC47).add hC48).add hC49)
  have he := hk.congr (f₂ := fun t =>
    ((-28) * (hpl [zero, zero, negOne, zero, negOne] t)) + ((-8) * (hpl [zero, zero, negOne,
    one, one] t)) + ((-16) * (hpl [zero, zero, negOne, one, negOne] t)) + ((-16) * (hpl [zero,
    zero, negOne, negOne, one] t)) + (104 * (hpl [zero, zero, negOne, negOne, negOne] t)) +
    ((-64) * (hpl [zero, negOne, zero, negOne, negOne] t))) (by
    intro t
    ring)
  convert he using 2
  norm_num
  ring

private theorem tendsto_i2P2Ul_lowPrim_Right11 (_a _b : ℝ) :
    Tendsto (fun t => ((-32) * (hpl [zero, negOne, negOne, zero, negOne] t)) + ((-192) * (hpl
    [zero, negOne, negOne, negOne, negOne] t)) + ((-64) * (hpl [negOne, zero, zero, negOne,
    negOne] t)) + (16 * (hpl [negOne, zero, one, one, negOne] t)) + (16 * (hpl [negOne, zero, one,
    negOne, one] t)) + (32 * (hpl [negOne, zero, one, negOne, negOne] t))) (𝓝[<] 1) (𝓝 (((-16) *
    (((((((-1) * (hpl [negOne, zero, one, one, negOne] 1)) + ((-1) * (hpl [negOne, zero, one,
    negOne, one] 1))) + ((-2) * (hpl [negOne, zero, one, negOne, negOne] 1))) + (2 * (hpl [zero,
    negOne, negOne, zero, negOne] 1))) + (4 * (hpl [negOne, zero, zero, negOne, negOne] 1))) + (12
    * (hpl [zero, negOne, negOne, negOne, negOne] 1)))))) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hi := ht.inv₀ one_ne_zero
  have hL := tendsto_log_one
  have h0mm0m := tendsto_hpl_of_head_ne_one (u := [zero, negOne, negOne, zero, negOne]) (by
  decide)
  have h0mmmm := tendsto_hpl_of_head_ne_one (u := [zero, negOne, negOne, negOne, negOne]) (by
  decide)
  have hm00mm := tendsto_hpl_of_head_ne_one (u := [negOne, zero, zero, negOne, negOne]) (by
  decide)
  have hm011m := tendsto_hpl_of_head_ne_one (u := [negOne, zero, one, one, negOne]) (by decide)
  have hm01m1 := tendsto_hpl_of_head_ne_one (u := [negOne, zero, one, negOne, one]) (by decide)
  have hm01mm := tendsto_hpl_of_head_ne_one (u := [negOne, zero, one, negOne, negOne]) (by decide)
  have hC50 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul ((-32))).mul h0mm0m)
  have hC51 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul ((-192))).mul h0mmmm)
  have hC52 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul ((-64))).mul hm00mm)
  have hC53 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul (16)).mul hm011m)
  have hC54 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul (16)).mul hm01m1)
  have hC55 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul (32)).mul hm01mm)
  have hk :=
    (((((hC50.add hC51).add hC52).add hC53).add hC54).add hC55)
  have he := hk.congr (f₂ := fun t =>
    ((-32) * (hpl [zero, negOne, negOne, zero, negOne] t)) + ((-192) * (hpl [zero, negOne,
    negOne, negOne, negOne] t)) + ((-64) * (hpl [negOne, zero, zero, negOne, negOne] t)) + (16 *
    (hpl [negOne, zero, one, one, negOne] t)) + (16 * (hpl [negOne, zero, one, negOne, one] t))
    + (32 * (hpl [negOne, zero, one, negOne, negOne] t))) (by
    intro t
    ring)
  convert he using 2
  norm_num
  ring

private theorem tendsto_i2P2Ul_lowPrim_Right12 (_a _b : ℝ) :
    Tendsto (fun t => ((-32) * (hpl [negOne, zero, negOne, zero, negOne] t)) + (16 * (hpl [negOne,
    zero, negOne, one, one] t)) + (32 * (hpl [negOne, zero, negOne, one, negOne] t)) + (32 * (hpl
    [negOne, zero, negOne, negOne, one] t)) + ((-336) * (hpl [negOne, zero, negOne, negOne,
    negOne] t)) + ((-32) * (hpl [negOne, negOne, zero, zero, negOne] t))) (𝓝[<] 1) (𝓝 ((16 *
    ((((((hpl [negOne, zero, negOne, one, one] 1) + ((-21) * (hpl [negOne, zero, negOne, negOne,
    negOne] 1))) + ((-2) * (hpl [negOne, zero, negOne, zero, negOne] 1))) + ((-2) * (hpl [negOne,
    negOne, zero, zero, negOne] 1))) + (2 * (hpl [negOne, zero, negOne, one, negOne] 1))) + (2 *
    (hpl [negOne, zero, negOne, negOne, one] 1)))))) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hi := ht.inv₀ one_ne_zero
  have hL := tendsto_log_one
  have hm0m0m := tendsto_hpl_of_head_ne_one (u := [negOne, zero, negOne, zero, negOne]) (by
  decide)
  have hm0m11 := tendsto_hpl_of_head_ne_one (u := [negOne, zero, negOne, one, one]) (by decide)
  have hm0m1m := tendsto_hpl_of_head_ne_one (u := [negOne, zero, negOne, one, negOne]) (by decide)
  have hm0mm1 := tendsto_hpl_of_head_ne_one (u := [negOne, zero, negOne, negOne, one]) (by decide)
  have hm0mmm := tendsto_hpl_of_head_ne_one (u := [negOne, zero, negOne, negOne, negOne]) (by
  decide)
  have hmm00m := tendsto_hpl_of_head_ne_one (u := [negOne, negOne, zero, zero, negOne]) (by
  decide)
  have hC56 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul ((-32))).mul hm0m0m)
  have hC57 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul (16)).mul hm0m11)
  have hC58 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul (32)).mul hm0m1m)
  have hC59 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul (32)).mul hm0mm1)
  have hC60 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul ((-336))).mul hm0mmm)
  have hC61 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul ((-32))).mul hmm00m)
  have hk :=
    (((((hC56.add hC57).add hC58).add hC59).add hC60).add hC61)
  have he := hk.congr (f₂ := fun t =>
    ((-32) * (hpl [negOne, zero, negOne, zero, negOne] t)) + (16 * (hpl [negOne, zero, negOne,
    one, one] t)) + (32 * (hpl [negOne, zero, negOne, one, negOne] t)) + (32 * (hpl [negOne,
    zero, negOne, negOne, one] t)) + ((-336) * (hpl [negOne, zero, negOne, negOne, negOne] t)) +
    ((-32) * (hpl [negOne, negOne, zero, zero, negOne] t))) (by
    intro t
    ring)
  convert he using 2
  norm_num
  ring

private theorem tendsto_i2P2Ul_lowPrim_Right13 (_a _b : ℝ) :
    Tendsto (fun t => (16 * (hpl [negOne, negOne, zero, one, one] t)) + (16 * (hpl [negOne,
    negOne, zero, one, negOne] t)) + (16 * (hpl [negOne, negOne, zero, negOne, one] t)) + ((-176)
    * (hpl [negOne, negOne, zero, negOne, negOne] t)) + ((-64) * (hpl [negOne, negOne, negOne,
    zero, negOne] t))) (𝓝[<] 1) (𝓝 ((16 * (((((hpl [negOne, negOne, zero, one, one] 1) + (hpl
    [negOne, negOne, zero, one, negOne] 1)) + (hpl [negOne, negOne, zero, negOne, one] 1)) +
    ((-11) * (hpl [negOne, negOne, zero, negOne, negOne] 1))) + ((-4) * (hpl [negOne, negOne,
    negOne, zero, negOne] 1)))))) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hi := ht.inv₀ one_ne_zero
  have hL := tendsto_log_one
  have hmm011 := tendsto_hpl_of_head_ne_one (u := [negOne, negOne, zero, one, one]) (by decide)
  have hmm01m := tendsto_hpl_of_head_ne_one (u := [negOne, negOne, zero, one, negOne]) (by decide)
  have hmm0m1 := tendsto_hpl_of_head_ne_one (u := [negOne, negOne, zero, negOne, one]) (by decide)
  have hmm0mm := tendsto_hpl_of_head_ne_one (u := [negOne, negOne, zero, negOne, negOne]) (by
  decide)
  have hmmm0m := tendsto_hpl_of_head_ne_one (u := [negOne, negOne, negOne, zero, negOne]) (by
  decide)
  have hC62 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul (16)).mul hmm011)
  have hC63 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul (16)).mul hmm01m)
  have hC64 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul (16)).mul hmm0m1)
  have hC65 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul ((-176))).mul hmm0mm)
  have hC66 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul ((-64))).mul hmmm0m)
  have hk :=
    ((((hC62.add hC63).add hC64).add hC65).add hC66)
  have he := hk.congr (f₂ := fun t =>
    (16 * (hpl [negOne, negOne, zero, one, one] t)) + (16 * (hpl [negOne, negOne, zero, one,
    negOne] t)) + (16 * (hpl [negOne, negOne, zero, negOne, one] t)) + ((-176) * (hpl [negOne,
    negOne, zero, negOne, negOne] t)) + ((-64) * (hpl [negOne, negOne, negOne, zero, negOne]
    t))) (by
    intro t
    ring)
  convert he using 2
  norm_num
  ring

/-- The antiderivative at the upper end of the low branch. -/
theorem tendsto_i2P2Ul_lowPrim_one :
    Tendsto (i2P2Ul_lowPrim (π^2/6) zeta3) (𝓝[<] 1)
      (𝓝 (487/4*zeta5-125/12*π^2*zeta3+37/360*π^4-2*π^2*log 2+
        14/3*π^2-28*zeta3)) := by
  let a := π^2/6
  let b := zeta3
  have hGroup0 := tendsto_i2P2Ul_lowPrim_Right0 a b
  have hGroup1 := tendsto_i2P2Ul_lowPrim_Right1 a b
  have hGroup2 := tendsto_i2P2Ul_lowPrim_Right2 a b
  have hGroup3 := tendsto_i2P2Ul_lowPrim_Right3 a b
  have hGroup4 := tendsto_i2P2Ul_lowPrim_Right4 a b
  have hGroup5 := tendsto_i2P2Ul_lowPrim_Right5 a b
  have hGroup6 := tendsto_i2P2Ul_lowPrim_Right6 a b
  have hGroup7 := tendsto_i2P2Ul_lowPrim_Right7 a b
  have hGroup8 := tendsto_i2P2Ul_lowPrim_Right8 a b
  have hGroup9 := tendsto_i2P2Ul_lowPrim_Right9 a b
  have hGroup10 := tendsto_i2P2Ul_lowPrim_Right10 a b
  have hGroup11 := tendsto_i2P2Ul_lowPrim_Right11 a b
  have hGroup12 := tendsto_i2P2Ul_lowPrim_Right12 a b
  have hGroup13 := tendsto_i2P2Ul_lowPrim_Right13 a b
  have hs :=
    (((((((((((((hGroup0.add hGroup1).add hGroup2).add hGroup3).add hGroup4).add hGroup5).add
    hGroup6).add hGroup7).add hGroup8).add hGroup9).add hGroup10).add hGroup11).add hGroup12).add
    hGroup13)
  unfold i2P2Ul_lowPrim
  convert hs using 2
  rw [hpl_negOne_at_one]
  rw [hpl_zero_one_at_one]
  rw [hpl_zero_negOne_at_one]
  rw [hpl_negOne_negOne_at_one]
  rw [hpl_zero_zero_one_at_one]
  rw [hpl_zero_zero_negOne_at_one]
  rw [hpl_zero_one_negOne_at_one]
  rw [hpl_zero_negOne_one_at_one]
  rw [hpl_zero_negOne_negOne_at_one]
  rw [hpl_negOne_zero_one_at_one]
  rw [hpl_negOne_zero_negOne_at_one]
  rw [hpl_negOne_negOne_negOne_at_one]
  rw [hpl_zero_zero_zero_negOne_at_one]
  rw [hpl_zero_zero_one_negOne_at_one]
  rw [hpl_zero_zero_negOne_one_at_one]
  rw [hpl_zero_zero_negOne_negOne_at_one]
  rw [hpl_zero_one_one_negOne_at_one]
  rw [hpl_zero_one_negOne_one_at_one]
  rw [hpl_zero_one_negOne_negOne_at_one]
  rw [hpl_zero_negOne_zero_negOne_at_one]
  rw [hpl_zero_negOne_one_one_at_one]
  rw [hpl_zero_negOne_one_negOne_at_one]
  rw [hpl_zero_negOne_negOne_one_at_one]
  rw [hpl_zero_negOne_negOne_negOne_at_one]
  rw [hpl_negOne_zero_zero_negOne_at_one]
  rw [hpl_negOne_zero_one_one_at_one]
  rw [hpl_negOne_zero_one_negOne_at_one]
  rw [hpl_negOne_zero_negOne_one_at_one]
  rw [hpl_negOne_zero_negOne_negOne_at_one]
  rw [hpl_negOne_negOne_zero_one_at_one]
  rw [hpl_negOne_negOne_zero_negOne_at_one]
  rw [hpl_zero_zero_zero_one_negOne_at_one]
  rw [hpl_zero_zero_zero_negOne_one_at_one]
  rw [hpl_zero_zero_zero_negOne_negOne_at_one]
  rw [hpl_zero_zero_one_zero_negOne_at_one]
  rw [hpl_zero_zero_one_one_negOne_at_one]
  rw [hpl_zero_zero_one_negOne_one_at_one]
  rw [hpl_zero_zero_one_negOne_negOne_at_one]
  rw [hpl_zero_zero_negOne_zero_negOne_at_one]
  rw [hpl_zero_zero_negOne_one_one_at_one]
  rw [hpl_zero_zero_negOne_one_negOne_at_one]
  rw [hpl_zero_zero_negOne_negOne_one_at_one]
  rw [hpl_zero_zero_negOne_negOne_negOne_at_one]
  rw [hpl_zero_negOne_zero_negOne_negOne_at_one]
  rw [hpl_zero_negOne_negOne_zero_negOne_at_one]
  rw [hpl_zero_negOne_negOne_negOne_negOne_at_one]
  rw [hpl_negOne_zero_zero_negOne_negOne_at_one]
  rw [hpl_negOne_zero_one_one_negOne_at_one]
  rw [hpl_negOne_zero_one_negOne_one_at_one]
  rw [hpl_negOne_zero_one_negOne_negOne_at_one]
  rw [hpl_negOne_zero_negOne_zero_negOne_at_one]
  rw [hpl_negOne_zero_negOne_one_one_at_one]
  rw [hpl_negOne_zero_negOne_one_negOne_at_one]
  rw [hpl_negOne_zero_negOne_negOne_one_at_one]
  rw [hpl_negOne_zero_negOne_negOne_negOne_at_one]
  rw [hpl_negOne_negOne_zero_zero_negOne_at_one]
  rw [hpl_negOne_negOne_zero_one_one_at_one]
  rw [hpl_negOne_negOne_zero_one_negOne_at_one]
  rw [hpl_negOne_negOne_zero_negOne_one_at_one]
  rw [hpl_negOne_negOne_zero_negOne_negOne_at_one]
  rw [hpl_negOne_negOne_negOne_zero_negOne_at_one]
  unfold a b
  ring

end QED.ThreeLoopD
