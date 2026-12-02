/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlHighPrimitive
import QED.ThreeLoopD.SetDMastersI2P2UlEndpointAux
import QED.ThreeLoopD.SetDMastersI9MThreeOuter

/-!
# Lower endpoint of the high-branch primitive

The simple poles divide HPLs with no trailing zero. The only
constant terms come from the linear coefficients of those words.
-/

public section

open Set Real Filter Topology QED.Polylog QED.Polylog.HPL
open QED.Polylog.HPL.Letter

namespace QED.ThreeLoopD

/-- The antiderivative at the lower end of the high branch. -/
theorem tendsto_i2P2Ul_highPrim_zero (a b : ℝ) :
    Tendsto (i2P2Ul_highPrim a b) (𝓝[>] 0) (𝓝 (4*a + 8*b + 12)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hM := tendsto_hpl_zero (w := [one]) (by decide)
  have hC0 :=
    (((((((((((((tendsto_i9M3_log_pow_mul_rpow_zero 4 (r := 1) one_pos).const_mul ((-5 / 12))).add
    ((tendsto_i9M3_log_pow_mul_rpow_zero 3 (r := 1) one_pos).const_mul ((17 / 6)))).add
    (((tendsto_i9M3_log_pow_mul_rpow_zero 2 (r := 1) one_pos).mul (hM.pow 1)).const_mul
    ((-4)))).add ((tendsto_i9M3_log_pow_mul_rpow_zero 2 (r := 1) one_pos).const_mul (((1 / 2) *
    ((-11) + (4 * a)))))).add (((tendsto_i9M3_log_pow_mul_rpow_zero 1 (r := 1) one_pos).mul
    (hM.pow 1)).const_mul ((-4)))).add ((tendsto_i9M3_log_pow_mul_rpow_zero 1 (r := 1)
    one_pos).const_mul ((((-3) + (4 * a)) + (8 * b))))).add ((tendsto_i9M3_log_pow_mul_rpow_zero 0
    (r := 1) one_pos).const_mul (((-4) * (((-3) + ((-2) * b)) + (2 * a)))))).add
    ((tendsto_i9M3_log_pow_mul_hpl_zero 4 (v := [one]) (by decide)).const_mul ((5 / 6)))).add
    (((tendsto_i9M3_log_pow_mul_hpl_zero 3 (v := [one]) (by decide)).mul (hM.pow 1)).const_mul
    (2))).add ((tendsto_i9M3_log_pow_mul_hpl_zero 3 (v := [one]) (by decide)).const_mul
    ((-5)))).add ((tendsto_i9M3_log_pow_mul_hpl_zero 2 (v := [one]) (by decide)).const_mul (((-4)
    * ((-1) + a))))).add ((tendsto_i9M3_log_pow_mul_hpl_zero 1 (v := [one]) (by decide)).const_mul
    (((-4) * ((-1) + (4 * b))))))
  have hm := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [negOne]) (by decide)
  have hRm := tendsto_i2P2Ul_log_pow_mul_hpl_linear (w := [negOne])
    (by decide) (by decide)
  have hcm : coef [negOne] 1 = 1 := by
    norm_num [coef, twistSum, Finset.sum_range_succ]
  have hC1 :=
    ((((((((((((((((hm 3).mul (ht.pow 1)).const_mul ((2 / 3))).add (((hm 2).mul (ht.pow
    1)).const_mul ((-7 / 2)))).add ((((hm 1).mul (ht.pow 1)).mul (hM.pow 1)).const_mul (4))).add
    (((hm 1).mul (ht.pow 1)).const_mul (((-2) * ((-5) + (2 * a)))))).add (((hm 0).mul (ht.pow
    1)).const_mul ((((-9) + ((-8) * b)) + (4 * a))))).add ((hm 2).const_mul ((-2)))).add (((hm
    1).mul (hM.pow 1)).const_mul ((-8)))).add ((hm 1).const_mul (16))).add ((hm 0).const_mul ((8 *
    a)))).add ((hRm 3).const_mul ((-2 / 3)))).add ((hRm 2).const_mul ((3 / 2)))).add (((hRm 1).mul
    (hM.pow 1)).const_mul (4))).add ((hRm 1).const_mul ((2 * (3 + (2 * a)))))).add ((hRm
    0).const_mul (((9 + (4 * a)) + (8 * b)))))
  have h01 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, one]) (by decide)
  have hC2 :=
    ((((((((((h01 2).mul (ht.pow 1)).const_mul (4)).add (((h01 1).mul (ht.pow 1)).const_mul
    (8))).add (((h01 0).mul (ht.pow 1)).const_mul (4))).add ((h01 3).const_mul ((-4 / 3)))).add
    (((h01 2).mul (hM.pow 1)).const_mul ((-12)))).add ((h01 2).const_mul (15))).add ((h01
    1).const_mul ((4 * ((-3) + (2 * a)))))).add ((h01 0).const_mul ((4 * ((-1) + (4 * b))))))
  have h0m := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, negOne]) (by decide)
  have hR0m := tendsto_i2P2Ul_log_pow_mul_hpl_linear (w := [zero, negOne])
    (by decide) (by decide)
  have hc0m : coef [zero, negOne] 1 = 1 := by
    norm_num [coef, twistSum, Finset.sum_range_succ]
  have hC3 :=
    ((((((((((((h0m 2).mul (ht.pow 1)).const_mul ((1 / 2))).add (((h0m 1).mul (ht.pow
    1)).const_mul ((-1)))).add (((h0m 0).mul (ht.pow 1)).const_mul (1))).add ((h0m 3).const_mul
    ((4 / 3)))).add ((h0m 2).const_mul ((-5)))).add ((h0m 1).const_mul (((-2) * (1 + (4 *
    a)))))).add ((h0m 0).const_mul (((-2) * (9 + (8 * b)))))).add ((hR0m 2).const_mul ((3 /
    2)))).add ((hR0m 1).const_mul (3))).add ((hR0m 0).const_mul (3)))
  have hm1 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [negOne, one]) (by decide)
  have hC4 :=
    ((hm1 1).const_mul (16))
  have hmm := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [negOne, negOne]) (by decide)
  have hRmm := tendsto_i2P2Ul_log_pow_mul_hpl_linear (w := [negOne, negOne])
    (by decide) (by decide)
  have hcmm : coef [negOne, negOne] 1 = 0 := by
    norm_num [coef, twistSum, Finset.sum_range_succ]
  have hC5 :=
    (((((((((hmm 2).mul (ht.pow 1)).const_mul ((-1))).add (((hmm 1).mul (ht.pow 1)).const_mul
    (2))).add (((hmm 0).mul (ht.pow 1)).const_mul ((-2)))).add ((hmm 1).const_mul (4))).add ((hRmm
    2).const_mul (1))).add ((hRmm 1).const_mul (2))).add ((hRmm 0).const_mul (2)))
  have h001 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, zero, one]) (by decide)
  have hC6 :=
    ((((((((h001 1).mul (ht.pow 1)).const_mul ((-8))).add (((h001 0).mul (ht.pow 1)).const_mul
    ((-8)))).add ((h001 2).const_mul (2))).add (((h001 1).mul (hM.pow 1)).const_mul (16))).add
    ((h001 1).const_mul ((-30)))).add ((h001 0).const_mul (((-8) * ((-2) + a)))))
  have h00m := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, zero, negOne]) (by decide)
  have hC7 :=
    ((((h00m 2).const_mul ((-5))).add ((h00m 1).const_mul (10))).add ((h00m 0).const_mul ((2 * (1
    + (4 * a))))))
  have h011 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, one, one]) (by decide)
  have hC8 :=
    ((h011 2).const_mul (12))
  have h01m := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, one, negOne]) (by decide)
  have hR01m := tendsto_i2P2Ul_log_pow_mul_hpl_linear (w := [zero, one, negOne])
    (by decide) (by decide)
  have hc01m : coef [zero, one, negOne] 1 = 0 := by
    norm_num [coef, twistSum, Finset.sum_range_succ]
  have hC9 :=
    (((((((h01m 1).mul (ht.pow 1)).const_mul ((-4))).add (((h01m 0).mul (ht.pow 1)).const_mul
    ((-4)))).add ((h01m 0).const_mul (8))).add ((hR01m 1).const_mul (4))).add ((hR01m 0).const_mul
    ((-4))))
  have h0m1 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, negOne, one]) (by decide)
  have hR0m1 := tendsto_i2P2Ul_log_pow_mul_hpl_linear (w := [zero, negOne, one])
    (by decide) (by decide)
  have hc0m1 : coef [zero, negOne, one] 1 = 0 := by
    norm_num [coef, twistSum, Finset.sum_range_succ]
  have hC10 :=
    (((((((h0m1 1).mul (ht.pow 1)).const_mul ((-4))).add (((h0m1 0).mul (ht.pow 1)).const_mul
    ((-4)))).add ((h0m1 0).const_mul ((-8)))).add ((hR0m1 1).const_mul (4))).add ((hR0m1
    0).const_mul ((-4))))
  have h0mm := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, negOne, negOne]) (by
    decide)
  have hC11 :=
    (((h0mm 2).const_mul ((-2))).add ((h0mm 0).const_mul ((-4))))
  have hm01 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [negOne, zero, one]) (by decide)
  have hRm01 := tendsto_i2P2Ul_log_pow_mul_hpl_linear (w := [negOne, zero, one])
    (by decide) (by decide)
  have hcm01 : coef [negOne, zero, one] 1 = 0 := by
    norm_num [coef, twistSum, Finset.sum_range_succ]
  have hC12 :=
    (((((((hm01 1).mul (ht.pow 1)).const_mul ((-4))).add (((hm01 0).mul (ht.pow 1)).const_mul
    ((-4)))).add ((hm01 0).const_mul ((-8)))).add ((hRm01 1).const_mul (4))).add ((hRm01
    0).const_mul ((-4))))
  have h0001 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, zero, zero, one]) (by
    decide)
  have hC13 :=
    (((h0001 1).const_mul ((-4))).add ((h0001 0).const_mul (30)))
  have h000m := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, zero, zero, negOne])
    (by decide)
  have hC14 :=
    (((h000m 1).const_mul (10)).add ((h000m 0).const_mul ((-10))))
  have h0011 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, zero, one, one]) (by
    decide)
  have hC15 :=
    ((h0011 1).const_mul ((-8)))
  have h001m := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, zero, one, negOne])
    (by decide)
  have hR001m := tendsto_i2P2Ul_log_pow_mul_hpl_linear (w := [zero, zero, one, negOne])
    (by decide) (by decide)
  have hc001m : coef [zero, zero, one, negOne] 1 = 0 := by
    norm_num [coef, twistSum, Finset.sum_range_succ]
  have hC16 :=
    (((((h001m 0).mul (ht.pow 1)).const_mul (8)).add ((h001m 1).const_mul ((-8)))).add ((hR001m
    0).const_mul ((-8))))
  have h00m1 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, zero, negOne, one])
    (by decide)
  have hR00m1 := tendsto_i2P2Ul_log_pow_mul_hpl_linear (w := [zero, zero, negOne, one])
    (by decide) (by decide)
  have hc00m1 : coef [zero, zero, negOne, one] 1 = 0 := by
    norm_num [coef, twistSum, Finset.sum_range_succ]
  have hC17 :=
    (((((h00m1 0).mul (ht.pow 1)).const_mul (8)).add ((h00m1 1).const_mul ((-8)))).add ((hR00m1
    0).const_mul ((-8))))
  have h00mm := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, zero, negOne, negOne])
    (by decide)
  have hC18 :=
    ((h00mm 1).const_mul (4))
  have h0101 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, one, zero, one]) (by
    decide)
  have hC19 :=
    ((h0101 1).const_mul (8))
  have h0m01 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, negOne, zero, one])
    (by decide)
  have hR0m01 := tendsto_i2P2Ul_log_pow_mul_hpl_linear (w := [zero, negOne, zero, one])
    (by decide) (by decide)
  have hc0m01 : coef [zero, negOne, zero, one] 1 = 0 := by
    norm_num [coef, twistSum, Finset.sum_range_succ]
  have hC20 :=
    (((((h0m01 0).mul (ht.pow 1)).const_mul (8)).add ((h0m01 1).const_mul ((-8)))).add ((hR0m01
    0).const_mul ((-8))))
  have hm001 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [negOne, zero, zero, one])
    (by decide)
  have hRm001 := tendsto_i2P2Ul_log_pow_mul_hpl_linear (w := [negOne, zero, zero, one])
    (by decide) (by decide)
  have hcm001 : coef [negOne, zero, zero, one] 1 = 0 := by
    norm_num [coef, twistSum, Finset.sum_range_succ]
  have hC21 :=
    ((((hm001 0).mul (ht.pow 1)).const_mul (8)).add ((hRm001 0).const_mul ((-8))))
  have h00001 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, zero, zero, zero,
    one]) (by decide)
  have hC22 :=
    ((h00001 0).const_mul (4))
  have h0000m := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, zero, zero, zero,
    negOne]) (by decide)
  have hC23 :=
    ((h0000m 0).const_mul ((-10)))
  have h00011 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, zero, zero, one,
    one]) (by decide)
  have hC24 :=
    ((h00011 0).const_mul ((-24)))
  have h0001m := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, zero, zero, one,
    negOne]) (by decide)
  have hC25 :=
    ((h0001m 0).const_mul (24))
  have h000m1 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, zero, zero, negOne,
    one]) (by decide)
  have hC26 :=
    ((h000m1 0).const_mul (24))
  have h000mm := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, zero, zero, negOne,
    negOne]) (by decide)
  have hC27 :=
    ((h000mm 0).const_mul ((-4)))
  have h00101 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, zero, one, zero,
    one]) (by decide)
  have hC28 :=
    ((h00101 0).const_mul ((-24)))
  have h00m01 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, zero, negOne, zero,
    one]) (by decide)
  have hC29 :=
    ((h00m01 0).const_mul (24))
  have h01001 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, one, zero, zero,
    one]) (by decide)
  have hC30 :=
    ((h01001 0).const_mul ((-16)))
  have h0m001 := fun n => tendsto_i9M3_log_pow_mul_hpl_zero n (v := [zero, negOne, zero, zero,
    one]) (by decide)
  have hC31 :=
    ((h0m001 0).const_mul (16))
  have hEnding :=
    (((tendsto_i9M3_log_pow_mul_hpl_zero 1 (v := [one]) (by decide)).const_mul (4)).add
    (tendsto_const_nhds (x := (4 * ((3 + a) + (2 * b))))))
  have hs :=
    ((((((((((((((((((((((((((((((((hC0.add hC1).add hC2).add hC3).add hC4).add hC5).add hC6).add
    hC7).add hC8).add hC9).add hC10).add hC11).add hC12).add hC13).add hC14).add hC15).add
    hC16).add hC17).add hC18).add hC19).add hC20).add hC21).add hC22).add hC23).add hC24).add
    hC25).add hC26).add hC27).add hC28).add hC29).add hC30).add hC31).add hEnding)
  simp only [zero_mul, mul_zero, add_zero, zero_add, rpow_one] at hs
  rw [show 4 * (3 + a + 2 * b) = 4*a + 8*b + 12 by ring] at hs
  refine hs.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht0
  unfold i2P2Ul_highPrim
  simp only [hcm, hc0m, hcmm, hc01m, hc0m1, hcm01, hc001m, hc00m1, hc0m01, hcm001]
  field_simp [ht0.1.ne']
  ring

end QED.ThreeLoopD
