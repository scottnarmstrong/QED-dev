/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlLowPrimitive
import QED.ThreeLoopD.SetDMastersI2P2UlEndpointAux
import QED.ThreeLoopD.SetDMastersI9MThreeOuter

/-!
# Lower endpoint of the low-branch primitive

The simple poles divide HPLs with no trailing zero. The only
constant terms come from the linear coefficients of those words.
-/

public section

open Set Real Filter Topology QED.Polylog QED.Polylog.HPL
open QED.Polylog.HPL.Letter

namespace QED.ThreeLoopD

private theorem tendsto_i2P2Ul_lowPrim_Left0 (a b : ℝ) :
    Tendsto (fun t => (((1 / 2) * (((((((((((((((((-20) * (log t)) * (hpl [one] t)) + (((-4) *
    (log t)) * a)) + ((2 * (hpl [one] t)) * ((log t)) ^ 2)) + ((2 * t) * (a) ^ 2)) + ((4 * (log
    t)) * ((hpl [one] t)) ^ 2)) + ((4 * (hpl [one] t)) * a)) + ((8 * t) * ((log t)) ^ 3)) + ((48 *
    t) * ((log t)) ^ 2)) + ((((-20) * (log t)) * a) * t)) + ((((-4) * (log t)) * t) * ((hpl [one]
    t)) ^ 2)) + ((((-4) * (hpl [one] t)) * a) * t)) + ((((-3) * a) * t) * ((log t)) ^ 2)) +
    ((((-2) * (hpl [one] t)) * t) * ((log t)) ^ 2)) + (((2 * (log t)) * b) * t)) + (((20 * (log
    t)) * (hpl [one] t)) * t)))) + (((((-1) * (hpl [negOne] t)) * (t)⁻¹) * ((((((((((((((((((((((b
    + ((-10) * (hpl [one] t))) + ((-6) * a)) + (2 * ((hpl [one] t)) ^ 2)) + (b * (t) ^ 2)) +
    (((-8) * a) * (t) ^ 2)) + (((-6) * a) * t)) + (((-2) * (log t)) * a)) + (((-2) * ((hpl [one]
    t)) ^ 2) * (t) ^ 2)) + ((2 * t) * (a) ^ 2)) + ((4 * t) * ((log t)) ^ 3)) + ((4 * ((log t)) ^
    3) * (t) ^ 2)) + ((10 * (hpl [one] t)) * (t) ^ 2)) + ((37 * t) * ((log t)) ^ 2)) + ((37 *
    ((log t)) ^ 2) * (t) ^ 2)) + ((38 * (log t)) * t)) + ((38 * (log t)) * (t) ^ 2)) + ((((-14) *
    (log t)) * a) * t)) + ((((-10) * (log t)) * a) * (t) ^ 2)) + ((((-4) * (log t)) * (hpl [one]
    t)) * t)) + ((((-3) * a) * t) * ((log t)) ^ 2)) + (((2 * (log t)) * b) * t)) + (((4 * (log t))
    * (hpl [one] t)) * (t) ^ 2)))) + (((hpl [zero, one] t) * (((((-2) * (log t)) + (t * ((log t))
    ^ 2)) + (((-8) * (log t)) * t)) + ((2 * a) * t))) + (((hpl [zero, negOne] t) * (t)⁻¹) *
    (((((((((((a + (2 * (hpl [one] t))) + (56 * t)) + (((-7) * a) * (t) ^ 2)) + (((-4) * (hpl
    [one] t)) * t)) + (((-4) * a) * t)) + ((2 * (hpl [one] t)) * (t) ^ 2)) + ((6 * t) * ((log t))
    ^ 2)) + ((9 * ((log t)) ^ 2) * (t) ^ 2)) + ((32 * (log t)) * (t) ^ 2)) + ((58 * (log t)) * t))
    + ((((-2) * (log t)) * a) * t))))) (𝓝[>] 0) (𝓝 (7*a-b)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hM := tendsto_hpl_zero (w := [one]) (by decide)
  have hC0 :=
    (((((((((((((tendsto_i9M3_log_pow_mul_rpow_zero 3 (r := 1) one_pos).const_mul (4)).add
    (((tendsto_i9M3_log_pow_mul_rpow_zero 2 (r := 1) one_pos).mul (hM.pow 1)).const_mul
    ((-1)))).add ((tendsto_i9M3_log_pow_mul_rpow_zero 2 (r := 1) one_pos).const_mul (((-3 / 2) *
    ((-16) + a))))).add (((tendsto_i9M3_log_pow_mul_rpow_zero 1 (r := 1) one_pos).mul (hM.pow
    2)).const_mul ((-2)))).add (((tendsto_i9M3_log_pow_mul_rpow_zero 1 (r := 1) one_pos).mul
    (hM.pow 1)).const_mul (10))).add ((tendsto_i9M3_log_pow_mul_rpow_zero 1 (r := 1)
    one_pos).const_mul ((b + ((-10) * a))))).add (((tendsto_i9M3_log_pow_mul_rpow_zero 0 (r := 1)
    one_pos).mul (hM.pow 1)).const_mul (((-2) * a)))).add ((tendsto_i9M3_log_pow_mul_rpow_zero 0
    (r := 1) one_pos).const_mul ((a) ^ 2))).add ((tendsto_i9M3_log_pow_mul_hpl_zero 2 (v := [one])
    (by decide)).const_mul (1))).add (((tendsto_i9M3_log_pow_mul_hpl_zero 1 (v := [one]) (by
    decide)).mul (hM.pow 1)).const_mul (2))).add ((tendsto_i9M3_log_pow_mul_hpl_zero 1 (v :=
    [one]) (by decide)).const_mul ((-10)))).add ((tendsto_i9M3_log_pow_mul_hpl_zero 0 (v := [one])
    (by decide)).const_mul ((2 * a))))
  have hm := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [negOne]) (by decide)
  have hRm := tendsto_i2P2Ul_log_pow_mul_hpl_linear (w := [negOne])
    (by decide) (by decide)
  have hcm : coef [negOne] 1 = 1 := by
    norm_num [coef, twistSum, Finset.sum_range_succ]
  have hC1 :=
    ((((((((((((((((((hm 3).mul (ht.pow 1)).const_mul ((-4))).add (((hm 2).mul (ht.pow
    1)).const_mul ((-37)))).add ((((hm 1).mul (ht.pow 1)).mul (hM.pow 1)).const_mul ((-4)))).add
    (((hm 1).mul (ht.pow 1)).const_mul ((2 * ((-19) + (5 * a)))))).add ((((hm 0).mul (ht.pow
    1)).mul (hM.pow 2)).const_mul (2))).add ((((hm 0).mul (ht.pow 1)).mul (hM.pow 1)).const_mul
    ((-10)))).add (((hm 0).mul (ht.pow 1)).const_mul ((((-1) * b) + (8 * a))))).add ((hm
    3).const_mul ((-4)))).add ((hm 2).const_mul (((-37) + (3 * a))))).add (((hm 1).mul (hM.pow
    1)).const_mul (4))).add ((hm 1).const_mul ((2 * (((-19) + ((-1) * b)) + (7 * a)))))).add ((hm
    0).const_mul ((((-2) * a) * ((-3) + a))))).add ((hRm 1).const_mul ((2 * a)))).add (((hRm
    0).mul (hM.pow 2)).const_mul ((-2)))).add (((hRm 0).mul (hM.pow 1)).const_mul (10))).add ((hRm
    0).const_mul ((((-1) * b) + (6 * a)))))
  have h01 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, one]) (by decide)
  have hC2 :=
    ((((((h01 2).mul (ht.pow 1)).const_mul (1)).add (((h01 1).mul (ht.pow 1)).const_mul
    ((-8)))).add (((h01 0).mul (ht.pow 1)).const_mul ((2 * a)))).add ((h01 1).const_mul ((-2))))
  have h0m := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, negOne]) (by decide)
  have hR0m := tendsto_i2P2Ul_log_pow_mul_hpl_linear (w := [zero, negOne])
    (by decide) (by decide)
  have hc0m : coef [zero, negOne] 1 = 1 := by
    norm_num [coef, twistSum, Finset.sum_range_succ]
  have hC3 :=
    ((((((((((((h0m 2).mul (ht.pow 1)).const_mul (9)).add (((h0m 1).mul (ht.pow 1)).const_mul
    (32))).add ((((h0m 0).mul (ht.pow 1)).mul (hM.pow 1)).const_mul (2))).add (((h0m 0).mul
    (ht.pow 1)).const_mul (((-7) * a)))).add ((h0m 2).const_mul (6))).add ((h0m 1).const_mul
    (((-2) * ((-29) + a))))).add (((h0m 0).mul (hM.pow 1)).const_mul ((-4)))).add ((h0m
    0).const_mul (((-4) * ((-14) + a))))).add (((hR0m 0).mul (hM.pow 1)).const_mul (2))).add
    ((hR0m 0).const_mul (a)))
  have hEnding :=
    (((((tendsto_i9M3_log_pow_mul_hpl_zero 0 (v := [one]) (by decide)).mul (hM.pow 1)).const_mul
    ((-2))).add ((tendsto_i9M3_log_pow_mul_hpl_zero 0 (v := [one]) (by decide)).const_mul
    (12))).add (tendsto_const_nhds (x := 7*a-b)))
  have hk :=
    ((((hC0.add hC1).add hC2).add hC3).add hEnding)
  simp only [zero_mul, mul_zero, add_zero, zero_add, rpow_one] at hk
  refine hk.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht0
  simp only [hcm, hc0m]
  field_simp [ht0.1.ne']
  ring

private theorem tendsto_i2P2Ul_lowPrim_Left1 (a b : ℝ) :
    Tendsto (fun t => (((-8) * (hpl [negOne, one] t)) * (log t)) + (((4 * (hpl [negOne, negOne]
    t)) * (t)⁻¹) * ((((((((((((((((-7) + ((-2) * (hpl [one] t))) + ((-2) * a)) + (3 * ((log t)) ^
    2)) + (7 * (t) ^ 2)) + (8 * (log t))) + (b * t)) + (((-5) * a) * t)) + (((-2) * a) * (t) ^ 2))
    + ((2 * (hpl [one] t)) * (t) ^ 2)) + ((2 * t) * ((log t)) ^ 3)) + ((7 * ((log t)) ^ 2) * (t) ^
    2)) + ((13 * t) * ((log t)) ^ 2)) + ((19 * (log t)) * t)) + ((19 * (log t)) * (t) ^ 2)) +
    ((((-6) * (log t)) * a) * t))) + (2 * (hpl [zero, zero, one] t)) + (((-2) * (hpl [zero, zero,
    negOne] t)) * (((27 + ((-2) * a)) + (8 * (log t))) + ((4 * (log t)) * t)))) (𝓝[>] 0) (𝓝 (0))
    := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hM := tendsto_hpl_zero (w := [one]) (by decide)
  have hm1 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [negOne, one]) (by decide)
  have hC4 :=
    ((hm1 1).const_mul ((-8)))
  have hmm := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [negOne, negOne]) (by decide)
  have hRmm := tendsto_i2P2Ul_log_pow_mul_hpl_linear (w := [negOne, negOne])
    (by decide) (by decide)
  have hcmm : coef [negOne, negOne] 1 = 0 := by
    norm_num [coef, twistSum, Finset.sum_range_succ]
  have hC5 :=
    ((((((((((((((hmm 2).mul (ht.pow 1)).const_mul (28)).add (((hmm 1).mul (ht.pow 1)).const_mul
    (76))).add ((((hmm 0).mul (ht.pow 1)).mul (hM.pow 1)).const_mul (8))).add (((hmm 0).mul
    (ht.pow 1)).const_mul (((-4) * ((-7) + (2 * a)))))).add ((hmm 3).const_mul (8))).add ((hmm
    2).const_mul (52))).add ((hmm 1).const_mul (((-4) * ((-19) + (6 * a)))))).add ((hmm
    0).const_mul (((-4) * (((-1) * b) + (5 * a)))))).add ((hRmm 2).const_mul (12))).add ((hRmm
    1).const_mul (32))).add (((hRmm 0).mul (hM.pow 1)).const_mul ((-8)))).add ((hRmm 0).const_mul
    (((-4) * (7 + (2 * a))))))
  have h001 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, zero, one]) (by decide)
  have hC6 :=
    ((h001 0).const_mul (2))
  have h00m := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, zero, negOne]) (by
    decide)
  have hC7 :=
    (((((h00m 1).mul (ht.pow 1)).const_mul ((-8))).add ((h00m 1).const_mul ((-16)))).add ((h00m
    0).const_mul ((2 * ((-27) + (2 * a))))))
  have hk :=
    (((hC4.add hC5).add hC6).add hC7)
  simp only [zero_mul, mul_zero, add_zero] at hk
  refine hk.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht0
  simp only [hcmm]
  field_simp [ht0.1.ne']
  ring

private theorem tendsto_i2P2Ul_lowPrim_Left2 (a _b : ℝ) :
    Tendsto (fun t => (((4 * (hpl [zero, one, one] t)) * (log t)) * t) + (((4 * (hpl [zero, one,
    negOne] t)) * (t)⁻¹) * (((2 + (2 * (t) ^ 2)) + (3 * t)) + ((log t) * (t) ^ 2))) + (((4 * (hpl
    [zero, negOne, one] t)) * (t)⁻¹) * (((2 + (2 * (t) ^ 2)) + (5 * t)) + ((log t) * (t) ^ 2))) +
    ((((-4) * (hpl [zero, negOne, negOne] t)) * (t)⁻¹) * ((((((15 + (4 * (log t))) + (15 * (t) ^
    2)) + (26 * t)) + (((-2) * a) * t)) + ((6 * (log t)) * t)) + ((15 * (log t)) * (t) ^ 2))) +
    (((2 * (hpl [negOne, zero, one] t)) * (t)⁻¹) * ((((4 + (4 * (t) ^ 2)) + (((-1) * t) * ((log
    t)) ^ 2)) + (((-2) * a) * t)) + ((6 * (log t)) * t))) + ((((-2) * (hpl [negOne, zero, negOne]
    t)) * (t)⁻¹) * (((((((15 + (4 * (log t))) + (6 * t)) + (15 * (t) ^ 2)) + (((-6) * a) * t)) +
    ((9 * t) * ((log t)) ^ 2)) + ((12 * (log t)) * (t) ^ 2)) + ((22 * (log t)) * t)))) (𝓝[>] 0) (𝓝
    (0)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hM := tendsto_hpl_zero (w := [one]) (by decide)
  have h011 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, one, one]) (by decide)
  have hC8 :=
    (((h011 1).mul (ht.pow 1)).const_mul (4))
  have h01m := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, one, negOne]) (by decide)
  have hR01m := tendsto_i2P2Ul_log_pow_mul_hpl_linear (w := [zero, one, negOne])
    (by decide) (by decide)
  have hc01m : coef [zero, one, negOne] 1 = 0 := by
    norm_num [coef, twistSum, Finset.sum_range_succ]
  have hC9 :=
    ((((((h01m 1).mul (ht.pow 1)).const_mul (4)).add (((h01m 0).mul (ht.pow 1)).const_mul
    (8))).add ((h01m 0).const_mul (12))).add ((hR01m 0).const_mul (8)))
  have h0m1 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, negOne, one]) (by decide)
  have hR0m1 := tendsto_i2P2Ul_log_pow_mul_hpl_linear (w := [zero, negOne, one])
    (by decide) (by decide)
  have hc0m1 : coef [zero, negOne, one] 1 = 0 := by
    norm_num [coef, twistSum, Finset.sum_range_succ]
  have hC10 :=
    ((((((h0m1 1).mul (ht.pow 1)).const_mul (4)).add (((h0m1 0).mul (ht.pow 1)).const_mul
    (8))).add ((h0m1 0).const_mul (20))).add ((hR0m1 0).const_mul (8)))
  have h0mm := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, negOne, negOne]) (by
    decide)
  have hR0mm := tendsto_i2P2Ul_log_pow_mul_hpl_linear (w := [zero, negOne, negOne])
    (by decide) (by decide)
  have hc0mm : coef [zero, negOne, negOne] 1 = 0 := by
    norm_num [coef, twistSum, Finset.sum_range_succ]
  have hC11 :=
    ((((((((h0mm 1).mul (ht.pow 1)).const_mul ((-60))).add (((h0mm 0).mul (ht.pow 1)).const_mul
    ((-60)))).add ((h0mm 1).const_mul ((-24)))).add ((h0mm 0).const_mul ((8 * ((-13) + a))))).add
    ((hR0mm 1).const_mul ((-16)))).add ((hR0mm 0).const_mul ((-60))))
  have hm01 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [negOne, zero, one]) (by decide)
  have hRm01 := tendsto_i2P2Ul_log_pow_mul_hpl_linear (w := [negOne, zero, one])
    (by decide) (by decide)
  have hcm01 : coef [negOne, zero, one] 1 = 0 := by
    norm_num [coef, twistSum, Finset.sum_range_succ]
  have hC12 :=
    (((((((hm01 0).mul (ht.pow 1)).const_mul (8)).add ((hm01 2).const_mul ((-2)))).add ((hm01
    1).const_mul (12))).add ((hm01 0).const_mul (((-4) * a)))).add ((hRm01 0).const_mul (8)))
  have hm0m := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [negOne, zero, negOne]) (by
    decide)
  have hRm0m := tendsto_i2P2Ul_log_pow_mul_hpl_linear (w := [negOne, zero, negOne])
    (by decide) (by decide)
  have hcm0m : coef [negOne, zero, negOne] 1 = 0 := by
    norm_num [coef, twistSum, Finset.sum_range_succ]
  have hC13 :=
    (((((((((hm0m 1).mul (ht.pow 1)).const_mul ((-24))).add (((hm0m 0).mul (ht.pow 1)).const_mul
    ((-30)))).add ((hm0m 2).const_mul ((-18)))).add ((hm0m 1).const_mul ((-44)))).add ((hm0m
    0).const_mul ((12 * ((-1) + a))))).add ((hRm0m 1).const_mul ((-8)))).add ((hRm0m 0).const_mul
    ((-30))))
  have hk :=
    (((((hC8.add hC9).add hC10).add hC11).add hC12).add hC13)
  simp only [zero_mul, mul_zero, add_zero] at hk
  refine hk.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht0
  simp only [hc01m, hc0m1, hc0mm, hcm01, hcm0m]
  field_simp [ht0.1.ne']
  ring

private theorem tendsto_i2P2Ul_lowPrim_Left3 (a _b : ℝ) :
    Tendsto (fun t => ((((-4) * (hpl [negOne, negOne, negOne] t)) * (t)⁻¹) * (((((((-9) + (9 * (t)
    ^ 2)) + (12 * (log t))) + (((-8) * a) * t)) + ((12 * (log t)) * (t) ^ 2)) + ((20 * t) * ((log
    t)) ^ 2)) + ((40 * (log t)) * t))) + (16 * (hpl [zero, zero, zero, negOne] t)) + ((((-4) *
    (hpl [zero, zero, one, negOne] t)) * (t)⁻¹) * (((-1) + (t) ^ 2) + ((-3) * t))) + ((((-4) *
    (hpl [zero, zero, negOne, one] t)) * (t)⁻¹) * (((-1) + (t) ^ 2) + ((-3) * t))) + (((8 * (hpl
    [zero, zero, negOne, negOne] t)) * (t)⁻¹) * ((((-1) + ((-8) * t)) + (5 * (t) ^ 2)) + (((-4) *
    (log t)) * t))) + (((((-2) * (hpl [zero, one, zero, negOne] t)) * (t)⁻¹) * (1 + t)) * ((-1) +
    t))) (𝓝[>] 0) (𝓝 (0)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hM := tendsto_hpl_zero (w := [one]) (by decide)
  have hmmm := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [negOne, negOne, negOne]) (by
    decide)
  have hRmmm := tendsto_i2P2Ul_log_pow_mul_hpl_linear (w := [negOne, negOne, negOne])
    (by decide) (by decide)
  have hcmmm : coef [negOne, negOne, negOne] 1 = 0 := by
    norm_num [coef, twistSum, Finset.sum_range_succ]
  have hC14 :=
    (((((((((hmmm 1).mul (ht.pow 1)).const_mul ((-48))).add (((hmmm 0).mul (ht.pow 1)).const_mul
    ((-36)))).add ((hmmm 2).const_mul ((-80)))).add ((hmmm 1).const_mul ((-160)))).add ((hmmm
    0).const_mul ((32 * a)))).add ((hRmmm 1).const_mul ((-48)))).add ((hRmmm 0).const_mul (36)))
  have h000m := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, zero, zero, negOne]) (by
    decide)
  have hC15 :=
    ((h000m 0).const_mul (16))
  have h001m := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, zero, one, negOne]) (by
    decide)
  have hR001m := tendsto_i2P2Ul_log_pow_mul_hpl_linear (w := [zero, zero, one, negOne])
    (by decide) (by decide)
  have hc001m : coef [zero, zero, one, negOne] 1 = 0 := by
    norm_num [coef, twistSum, Finset.sum_range_succ]
  have hC16 :=
    (((((h001m 0).mul (ht.pow 1)).const_mul ((-4))).add ((h001m 0).const_mul (12))).add ((hR001m
    0).const_mul (4)))
  have h00m1 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, zero, negOne, one]) (by
    decide)
  have hR00m1 := tendsto_i2P2Ul_log_pow_mul_hpl_linear (w := [zero, zero, negOne, one])
    (by decide) (by decide)
  have hc00m1 : coef [zero, zero, negOne, one] 1 = 0 := by
    norm_num [coef, twistSum, Finset.sum_range_succ]
  have hC17 :=
    (((((h00m1 0).mul (ht.pow 1)).const_mul ((-4))).add ((h00m1 0).const_mul (12))).add ((hR00m1
    0).const_mul (4)))
  have h00mm := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, zero, negOne, negOne])
    (by decide)
  have hR00mm := tendsto_i2P2Ul_log_pow_mul_hpl_linear (w := [zero, zero, negOne, negOne])
    (by decide) (by decide)
  have hc00mm : coef [zero, zero, negOne, negOne] 1 = 0 := by
    norm_num [coef, twistSum, Finset.sum_range_succ]
  have hC18 :=
    ((((((h00mm 0).mul (ht.pow 1)).const_mul (40)).add ((h00mm 1).const_mul ((-32)))).add ((h00mm
    0).const_mul ((-64)))).add ((hR00mm 0).const_mul ((-8))))
  have h010m := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, one, zero, negOne]) (by
    decide)
  have hR010m := tendsto_i2P2Ul_log_pow_mul_hpl_linear (w := [zero, one, zero, negOne])
    (by decide) (by decide)
  have hc010m : coef [zero, one, zero, negOne] 1 = 0 := by
    norm_num [coef, twistSum, Finset.sum_range_succ]
  have hC19 :=
    ((((h010m 0).mul (ht.pow 1)).const_mul ((-2))).add ((hR010m 0).const_mul (2)))
  have hk :=
    (((((hC14.add hC15).add hC16).add hC17).add hC18).add hC19)
  simp only [zero_mul, mul_zero, add_zero] at hk
  refine hk.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht0
  simp only [hcmmm, hc001m, hc00m1, hc00mm, hc010m]
  field_simp [ht0.1.ne']
  ring

private theorem tendsto_i2P2Ul_lowPrim_Left4 (_a _b : ℝ) :
    Tendsto (fun t => ((((-4) * (hpl [zero, one, one, negOne] t)) * (t)⁻¹) * (1 + (t) ^ 2)) +
    ((((-4) * (hpl [zero, one, negOne, one] t)) * (t)⁻¹) * (1 + (t) ^ 2)) + ((((-8) * (hpl [zero,
    one, negOne, negOne] t)) * (t)⁻¹) * (1 + (t) ^ 2)) + ((((-2) * (hpl [zero, negOne, zero, one]
    t)) * (t)⁻¹) * (((-1) + (t) ^ 2) + (((-2) * (log t)) * t))) + (((4 * (hpl [zero, negOne, zero,
    negOne] t)) * (t)⁻¹) * (((-1) + (5 * (t) ^ 2)) + ((5 * (log t)) * t))) + ((((-4) * (hpl [zero,
    negOne, one, one] t)) * (t)⁻¹) * (1 + (t) ^ 2))) (𝓝[>] 0) (𝓝 (0)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hM := tendsto_hpl_zero (w := [one]) (by decide)
  have h011m := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, one, one, negOne]) (by
    decide)
  have hR011m := tendsto_i2P2Ul_log_pow_mul_hpl_linear (w := [zero, one, one, negOne])
    (by decide) (by decide)
  have hc011m : coef [zero, one, one, negOne] 1 = 0 := by
    norm_num [coef, twistSum, Finset.sum_range_succ]
  have hC20 :=
    ((((h011m 0).mul (ht.pow 1)).const_mul ((-4))).add ((hR011m 0).const_mul ((-4))))
  have h01m1 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, one, negOne, one]) (by
    decide)
  have hR01m1 := tendsto_i2P2Ul_log_pow_mul_hpl_linear (w := [zero, one, negOne, one])
    (by decide) (by decide)
  have hc01m1 : coef [zero, one, negOne, one] 1 = 0 := by
    norm_num [coef, twistSum, Finset.sum_range_succ]
  have hC21 :=
    ((((h01m1 0).mul (ht.pow 1)).const_mul ((-4))).add ((hR01m1 0).const_mul ((-4))))
  have h01mm := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, one, negOne, negOne])
    (by decide)
  have hR01mm := tendsto_i2P2Ul_log_pow_mul_hpl_linear (w := [zero, one, negOne, negOne])
    (by decide) (by decide)
  have hc01mm : coef [zero, one, negOne, negOne] 1 = 0 := by
    norm_num [coef, twistSum, Finset.sum_range_succ]
  have hC22 :=
    ((((h01mm 0).mul (ht.pow 1)).const_mul ((-8))).add ((hR01mm 0).const_mul ((-8))))
  have h0m01 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, negOne, zero, one]) (by
    decide)
  have hR0m01 := tendsto_i2P2Ul_log_pow_mul_hpl_linear (w := [zero, negOne, zero, one])
    (by decide) (by decide)
  have hc0m01 : coef [zero, negOne, zero, one] 1 = 0 := by
    norm_num [coef, twistSum, Finset.sum_range_succ]
  have hC23 :=
    (((((h0m01 0).mul (ht.pow 1)).const_mul ((-2))).add ((h0m01 1).const_mul (4))).add ((hR0m01
    0).const_mul (2)))
  have h0m0m := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, negOne, zero, negOne])
    (by decide)
  have hR0m0m := tendsto_i2P2Ul_log_pow_mul_hpl_linear (w := [zero, negOne, zero, negOne])
    (by decide) (by decide)
  have hc0m0m : coef [zero, negOne, zero, negOne] 1 = 0 := by
    norm_num [coef, twistSum, Finset.sum_range_succ]
  have hC24 :=
    (((((h0m0m 0).mul (ht.pow 1)).const_mul (20)).add ((h0m0m 1).const_mul (20))).add ((hR0m0m
    0).const_mul ((-4))))
  have h0m11 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, negOne, one, one]) (by
    decide)
  have hR0m11 := tendsto_i2P2Ul_log_pow_mul_hpl_linear (w := [zero, negOne, one, one])
    (by decide) (by decide)
  have hc0m11 : coef [zero, negOne, one, one] 1 = 0 := by
    norm_num [coef, twistSum, Finset.sum_range_succ]
  have hC25 :=
    ((((h0m11 0).mul (ht.pow 1)).const_mul ((-4))).add ((hR0m11 0).const_mul ((-4))))
  have hk :=
    (((((hC20.add hC21).add hC22).add hC23).add hC24).add hC25)
  simp only [zero_mul, mul_zero, add_zero] at hk
  refine hk.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht0
  simp only [hc011m, hc01m1, hc01mm, hc0m01, hc0m0m, hc0m11]
  field_simp [ht0.1.ne']
  ring

private theorem tendsto_i2P2Ul_lowPrim_Left5 (_a _b : ℝ) :
    Tendsto (fun t => ((((-8) * (hpl [zero, negOne, one, negOne] t)) * (t)⁻¹) * (1 + (t) ^ 2)) +
    ((((-8) * (hpl [zero, negOne, negOne, one] t)) * (t)⁻¹) * (1 + (t) ^ 2)) + (((4 * (hpl [zero,
    negOne, negOne, negOne] t)) * (t)⁻¹) * (((21 + (21 * (t) ^ 2)) + (40 * t)) + ((16 * (log t)) *
    t))) + (((8 * (hpl [negOne, zero, zero, negOne] t)) * (t)⁻¹) * ((1 + (t) ^ 2) + ((2 * (log t))
    * t))) + ((((-4) * (hpl [negOne, zero, one, one] t)) * (t)⁻¹) * ((1 + (t) ^ 2) + ((2 * (log
    t)) * t))) + ((((-4) * (hpl [negOne, zero, one, negOne] t)) * (t)⁻¹) * (((1 + (t) ^ 2) + (6 *
    t)) + ((2 * (log t)) * t)))) (𝓝[>] 0) (𝓝 (0)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hM := tendsto_hpl_zero (w := [one]) (by decide)
  have h0m1m := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, negOne, one, negOne])
    (by decide)
  have hR0m1m := tendsto_i2P2Ul_log_pow_mul_hpl_linear (w := [zero, negOne, one, negOne])
    (by decide) (by decide)
  have hc0m1m : coef [zero, negOne, one, negOne] 1 = 0 := by
    norm_num [coef, twistSum, Finset.sum_range_succ]
  have hC26 :=
    ((((h0m1m 0).mul (ht.pow 1)).const_mul ((-8))).add ((hR0m1m 0).const_mul ((-8))))
  have h0mm1 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, negOne, negOne, one])
    (by decide)
  have hR0mm1 := tendsto_i2P2Ul_log_pow_mul_hpl_linear (w := [zero, negOne, negOne, one])
    (by decide) (by decide)
  have hc0mm1 : coef [zero, negOne, negOne, one] 1 = 0 := by
    norm_num [coef, twistSum, Finset.sum_range_succ]
  have hC27 :=
    ((((h0mm1 0).mul (ht.pow 1)).const_mul ((-8))).add ((hR0mm1 0).const_mul ((-8))))
  have h0mmm := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, negOne, negOne, negOne])
    (by decide)
  have hR0mmm := tendsto_i2P2Ul_log_pow_mul_hpl_linear (w := [zero, negOne, negOne, negOne])
    (by decide) (by decide)
  have hc0mmm : coef [zero, negOne, negOne, negOne] 1 = 0 := by
    norm_num [coef, twistSum, Finset.sum_range_succ]
  have hC28 :=
    ((((((h0mmm 0).mul (ht.pow 1)).const_mul (84)).add ((h0mmm 1).const_mul (64))).add ((h0mmm
    0).const_mul (160))).add ((hR0mmm 0).const_mul (84)))
  have hm00m := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [negOne, zero, zero, negOne])
    (by decide)
  have hRm00m := tendsto_i2P2Ul_log_pow_mul_hpl_linear (w := [negOne, zero, zero, negOne])
    (by decide) (by decide)
  have hcm00m : coef [negOne, zero, zero, negOne] 1 = 0 := by
    norm_num [coef, twistSum, Finset.sum_range_succ]
  have hC29 :=
    (((((hm00m 0).mul (ht.pow 1)).const_mul (8)).add ((hm00m 1).const_mul (16))).add ((hRm00m
    0).const_mul (8)))
  have hm011 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [negOne, zero, one, one]) (by
    decide)
  have hRm011 := tendsto_i2P2Ul_log_pow_mul_hpl_linear (w := [negOne, zero, one, one])
    (by decide) (by decide)
  have hcm011 : coef [negOne, zero, one, one] 1 = 0 := by
    norm_num [coef, twistSum, Finset.sum_range_succ]
  have hC30 :=
    (((((hm011 0).mul (ht.pow 1)).const_mul ((-4))).add ((hm011 1).const_mul ((-8)))).add ((hRm011
    0).const_mul ((-4))))
  have hm01m := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [negOne, zero, one, negOne])
    (by decide)
  have hRm01m := tendsto_i2P2Ul_log_pow_mul_hpl_linear (w := [negOne, zero, one, negOne])
    (by decide) (by decide)
  have hcm01m : coef [negOne, zero, one, negOne] 1 = 0 := by
    norm_num [coef, twistSum, Finset.sum_range_succ]
  have hC31 :=
    ((((((hm01m 0).mul (ht.pow 1)).const_mul ((-4))).add ((hm01m 1).const_mul ((-8)))).add ((hm01m
    0).const_mul ((-24)))).add ((hRm01m 0).const_mul ((-4))))
  have hk :=
    (((((hC26.add hC27).add hC28).add hC29).add hC30).add hC31)
  simp only [zero_mul, mul_zero, add_zero] at hk
  refine hk.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht0
  simp only [hc0m1m, hc0mm1, hc0mmm, hcm00m, hcm011, hcm01m]
  field_simp [ht0.1.ne']
  ring

private theorem tendsto_i2P2Ul_lowPrim_Left6 (_a _b : ℝ) :
    Tendsto (fun t => ((((-4) * (hpl [negOne, zero, negOne, one] t)) * (t)⁻¹) * (((1 + (t) ^ 2) +
    (6 * t)) + ((2 * (log t)) * t))) + (((4 * (hpl [negOne, zero, negOne, negOne] t)) * (t)⁻¹) *
    (((11 + (11 * (t) ^ 2)) + (44 * t)) + ((38 * (log t)) * t))) + ((-24) * (hpl [negOne, negOne,
    zero, one] t)) + (((8 * (hpl [negOne, negOne, zero, negOne] t)) * (t)⁻¹) * (((2 + (2 * (t) ^
    2)) + (11 * t)) + ((8 * (log t)) * t))) + ((192 * (hpl [negOne, negOne, negOne, negOne] t)) *
    (log t)) + (8 * (hpl [zero, zero, zero, one, negOne] t))) (𝓝[>] 0) (𝓝 (0)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hM := tendsto_hpl_zero (w := [one]) (by decide)
  have hm0m1 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [negOne, zero, negOne, one])
    (by decide)
  have hRm0m1 := tendsto_i2P2Ul_log_pow_mul_hpl_linear (w := [negOne, zero, negOne, one])
    (by decide) (by decide)
  have hcm0m1 : coef [negOne, zero, negOne, one] 1 = 0 := by
    norm_num [coef, twistSum, Finset.sum_range_succ]
  have hC32 :=
    ((((((hm0m1 0).mul (ht.pow 1)).const_mul ((-4))).add ((hm0m1 1).const_mul ((-8)))).add ((hm0m1
    0).const_mul ((-24)))).add ((hRm0m1 0).const_mul ((-4))))
  have hm0mm := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [negOne, zero, negOne, negOne])
    (by decide)
  have hRm0mm := tendsto_i2P2Ul_log_pow_mul_hpl_linear (w := [negOne, zero, negOne, negOne])
    (by decide) (by decide)
  have hcm0mm : coef [negOne, zero, negOne, negOne] 1 = 0 := by
    norm_num [coef, twistSum, Finset.sum_range_succ]
  have hC33 :=
    ((((((hm0mm 0).mul (ht.pow 1)).const_mul (44)).add ((hm0mm 1).const_mul (152))).add ((hm0mm
    0).const_mul (176))).add ((hRm0mm 0).const_mul (44)))
  have hmm01 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [negOne, negOne, zero, one])
    (by decide)
  have hC34 :=
    ((hmm01 0).const_mul ((-24)))
  have hmm0m := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [negOne, negOne, zero, negOne])
    (by decide)
  have hRmm0m := tendsto_i2P2Ul_log_pow_mul_hpl_linear (w := [negOne, negOne, zero, negOne])
    (by decide) (by decide)
  have hcmm0m : coef [negOne, negOne, zero, negOne] 1 = 0 := by
    norm_num [coef, twistSum, Finset.sum_range_succ]
  have hC35 :=
    ((((((hmm0m 0).mul (ht.pow 1)).const_mul (16)).add ((hmm0m 1).const_mul (64))).add ((hmm0m
    0).const_mul (88))).add ((hRmm0m 0).const_mul (16)))
  have hmmmm := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [negOne, negOne, negOne,
    negOne]) (by decide)
  have hC36 :=
    ((hmmmm 1).const_mul (192))
  have h0001m := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, zero, zero, one,
    negOne]) (by decide)
  have hC37 :=
    ((h0001m 0).const_mul (8))
  have hk :=
    (((((hC32.add hC33).add hC34).add hC35).add hC36).add hC37)
  simp only [zero_mul, mul_zero, add_zero] at hk
  refine hk.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht0
  simp only [hcm0m1, hcm0mm, hcmm0m]
  field_simp [ht0.1.ne']
  ring

private theorem tendsto_i2P2Ul_lowPrim_Left7 (_a _b : ℝ) :
    Tendsto (fun t => (8 * (hpl [zero, zero, zero, negOne, one] t)) + (16 * (hpl [zero, zero,
    zero, negOne, negOne] t)) + (4 * (hpl [zero, zero, one, zero, negOne] t)) + ((-8) * (hpl
    [zero, zero, one, one, negOne] t)) + ((-8) * (hpl [zero, zero, one, negOne, one] t)) + ((-16)
    * (hpl [zero, zero, one, negOne, negOne] t))) (𝓝[>] 0) (𝓝 (0)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hM := tendsto_hpl_zero (w := [one]) (by decide)
  have h000m1 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, zero, zero, negOne,
    one]) (by decide)
  have hC38 :=
    ((h000m1 0).const_mul (8))
  have h000mm := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, zero, zero, negOne,
    negOne]) (by decide)
  have hC39 :=
    ((h000mm 0).const_mul (16))
  have h0010m := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, zero, one, zero,
    negOne]) (by decide)
  have hC40 :=
    ((h0010m 0).const_mul (4))
  have h0011m := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, zero, one, one,
    negOne]) (by decide)
  have hC41 :=
    ((h0011m 0).const_mul ((-8)))
  have h001m1 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, zero, one, negOne,
    one]) (by decide)
  have hC42 :=
    ((h001m1 0).const_mul ((-8)))
  have h001mm := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, zero, one, negOne,
    negOne]) (by decide)
  have hC43 :=
    ((h001mm 0).const_mul ((-16)))
  have hk :=
    (((((hC38.add hC39).add hC40).add hC41).add hC42).add hC43)
  simp only [mul_zero, add_zero] at hk
  refine hk.congr ?_
  intro t
  ring

private theorem tendsto_i2P2Ul_lowPrim_Left8 (_a _b : ℝ) :
    Tendsto (fun t => ((-28) * (hpl [zero, zero, negOne, zero, negOne] t)) + ((-8) * (hpl [zero,
    zero, negOne, one, one] t)) + ((-16) * (hpl [zero, zero, negOne, one, negOne] t)) + ((-16) *
    (hpl [zero, zero, negOne, negOne, one] t)) + (104 * (hpl [zero, zero, negOne, negOne, negOne]
    t)) + ((-64) * (hpl [zero, negOne, zero, negOne, negOne] t))) (𝓝[>] 0) (𝓝 (0)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hM := tendsto_hpl_zero (w := [one]) (by decide)
  have h00m0m := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, zero, negOne, zero,
    negOne]) (by decide)
  have hC44 :=
    ((h00m0m 0).const_mul ((-28)))
  have h00m11 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, zero, negOne, one,
    one]) (by decide)
  have hC45 :=
    ((h00m11 0).const_mul ((-8)))
  have h00m1m := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, zero, negOne, one,
    negOne]) (by decide)
  have hC46 :=
    ((h00m1m 0).const_mul ((-16)))
  have h00mm1 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, zero, negOne, negOne,
    one]) (by decide)
  have hC47 :=
    ((h00mm1 0).const_mul ((-16)))
  have h00mmm := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, zero, negOne, negOne,
    negOne]) (by decide)
  have hC48 :=
    ((h00mmm 0).const_mul (104))
  have h0m0mm := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, negOne, zero, negOne,
    negOne]) (by decide)
  have hC49 :=
    ((h0m0mm 0).const_mul ((-64)))
  have hk :=
    (((((hC44.add hC45).add hC46).add hC47).add hC48).add hC49)
  simp only [mul_zero, add_zero] at hk
  refine hk.congr ?_
  intro t
  ring

private theorem tendsto_i2P2Ul_lowPrim_Left9 (_a _b : ℝ) :
    Tendsto (fun t => ((-32) * (hpl [zero, negOne, negOne, zero, negOne] t)) + ((-192) * (hpl
    [zero, negOne, negOne, negOne, negOne] t)) + ((-64) * (hpl [negOne, zero, zero, negOne,
    negOne] t)) + (16 * (hpl [negOne, zero, one, one, negOne] t)) + (16 * (hpl [negOne, zero, one,
    negOne, one] t)) + (32 * (hpl [negOne, zero, one, negOne, negOne] t))) (𝓝[>] 0) (𝓝 (0)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hM := tendsto_hpl_zero (w := [one]) (by decide)
  have h0mm0m := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, negOne, negOne, zero,
    negOne]) (by decide)
  have hC50 :=
    ((h0mm0m 0).const_mul ((-32)))
  have h0mmmm := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, negOne, negOne, negOne,
    negOne]) (by decide)
  have hC51 :=
    ((h0mmmm 0).const_mul ((-192)))
  have hm00mm := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [negOne, zero, zero, negOne,
    negOne]) (by decide)
  have hC52 :=
    ((hm00mm 0).const_mul ((-64)))
  have hm011m := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [negOne, zero, one, one,
    negOne]) (by decide)
  have hC53 :=
    ((hm011m 0).const_mul (16))
  have hm01m1 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [negOne, zero, one, negOne,
    one]) (by decide)
  have hC54 :=
    ((hm01m1 0).const_mul (16))
  have hm01mm := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [negOne, zero, one, negOne,
    negOne]) (by decide)
  have hC55 :=
    ((hm01mm 0).const_mul (32))
  have hk :=
    (((((hC50.add hC51).add hC52).add hC53).add hC54).add hC55)
  simp only [mul_zero, add_zero] at hk
  refine hk.congr ?_
  intro t
  ring

private theorem tendsto_i2P2Ul_lowPrim_Left10 (_a _b : ℝ) :
    Tendsto (fun t => ((-32) * (hpl [negOne, zero, negOne, zero, negOne] t)) + (16 * (hpl [negOne,
    zero, negOne, one, one] t)) + (32 * (hpl [negOne, zero, negOne, one, negOne] t)) + (32 * (hpl
    [negOne, zero, negOne, negOne, one] t)) + ((-336) * (hpl [negOne, zero, negOne, negOne,
    negOne] t)) + ((-32) * (hpl [negOne, negOne, zero, zero, negOne] t))) (𝓝[>] 0) (𝓝 (0)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hM := tendsto_hpl_zero (w := [one]) (by decide)
  have hm0m0m := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [negOne, zero, negOne, zero,
    negOne]) (by decide)
  have hC56 :=
    ((hm0m0m 0).const_mul ((-32)))
  have hm0m11 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [negOne, zero, negOne, one,
    one]) (by decide)
  have hC57 :=
    ((hm0m11 0).const_mul (16))
  have hm0m1m := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [negOne, zero, negOne, one,
    negOne]) (by decide)
  have hC58 :=
    ((hm0m1m 0).const_mul (32))
  have hm0mm1 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [negOne, zero, negOne, negOne,
    one]) (by decide)
  have hC59 :=
    ((hm0mm1 0).const_mul (32))
  have hm0mmm := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [negOne, zero, negOne, negOne,
    negOne]) (by decide)
  have hC60 :=
    ((hm0mmm 0).const_mul ((-336)))
  have hmm00m := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [negOne, negOne, zero, zero,
    negOne]) (by decide)
  have hC61 :=
    ((hmm00m 0).const_mul ((-32)))
  have hk :=
    (((((hC56.add hC57).add hC58).add hC59).add hC60).add hC61)
  simp only [mul_zero, add_zero] at hk
  refine hk.congr ?_
  intro t
  ring

private theorem tendsto_i2P2Ul_lowPrim_Left11 (_a _b : ℝ) :
    Tendsto (fun t => (16 * (hpl [negOne, negOne, zero, one, one] t)) + (16 * (hpl [negOne,
    negOne, zero, one, negOne] t)) + (16 * (hpl [negOne, negOne, zero, negOne, one] t)) + ((-176)
    * (hpl [negOne, negOne, zero, negOne, negOne] t)) + ((-64) * (hpl [negOne, negOne, negOne,
    zero, negOne] t))) (𝓝[>] 0) (𝓝 (0)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hM := tendsto_hpl_zero (w := [one]) (by decide)
  have hmm011 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [negOne, negOne, zero, one,
    one]) (by decide)
  have hC62 :=
    ((hmm011 0).const_mul (16))
  have hmm01m := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [negOne, negOne, zero, one,
    negOne]) (by decide)
  have hC63 :=
    ((hmm01m 0).const_mul (16))
  have hmm0m1 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [negOne, negOne, zero, negOne,
    one]) (by decide)
  have hC64 :=
    ((hmm0m1 0).const_mul (16))
  have hmm0mm := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [negOne, negOne, zero, negOne,
    negOne]) (by decide)
  have hC65 :=
    ((hmm0mm 0).const_mul ((-176)))
  have hmmm0m := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [negOne, negOne, negOne, zero,
    negOne]) (by decide)
  have hC66 :=
    ((hmmm0m 0).const_mul ((-64)))
  have hk :=
    ((((hC62.add hC63).add hC64).add hC65).add hC66)
  simp only [mul_zero, add_zero] at hk
  refine hk.congr ?_
  intro t
  ring

/-- The antiderivative at the lower end of the low branch. -/
theorem tendsto_i2P2Ul_lowPrim_zero (a b : ℝ) :
    Tendsto (i2P2Ul_lowPrim a b) (𝓝[>] 0) (𝓝 (7*a-b)) := by
  have hGroup0 := tendsto_i2P2Ul_lowPrim_Left0 a b
  have hGroup1 := tendsto_i2P2Ul_lowPrim_Left1 a b
  have hGroup2 := tendsto_i2P2Ul_lowPrim_Left2 a b
  have hGroup3 := tendsto_i2P2Ul_lowPrim_Left3 a b
  have hGroup4 := tendsto_i2P2Ul_lowPrim_Left4 a b
  have hGroup5 := tendsto_i2P2Ul_lowPrim_Left5 a b
  have hGroup6 := tendsto_i2P2Ul_lowPrim_Left6 a b
  have hGroup7 := tendsto_i2P2Ul_lowPrim_Left7 a b
  have hGroup8 := tendsto_i2P2Ul_lowPrim_Left8 a b
  have hGroup9 := tendsto_i2P2Ul_lowPrim_Left9 a b
  have hGroup10 := tendsto_i2P2Ul_lowPrim_Left10 a b
  have hGroup11 := tendsto_i2P2Ul_lowPrim_Left11 a b
  have hs :=
    (((((((((((hGroup0.add hGroup1).add hGroup2).add hGroup3).add hGroup4).add hGroup5).add
    hGroup6).add hGroup7).add hGroup8).add hGroup9).add hGroup10).add hGroup11)
  unfold i2P2Ul_lowPrim
  simpa only [add_zero] using hs

end QED.ThreeLoopD
