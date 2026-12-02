/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlHighPrimitive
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

/-!
# Upper endpoint of the high-branch primitive

Each positive power of the singular logarithm is multiplied by
at least one regular logarithm.
-/

public section

open Set Real Filter Topology QED.Polylog QED.Polylog.HPL
open QED.Polylog.HPL.Letter

namespace QED.ThreeLoopD

/-- The antiderivative at the upper end of the high branch. -/
theorem tendsto_i2P2Ul_highPrim_one :
    Tendsto (i2P2Ul_highPrim (π^2/6) zeta3) (𝓝[<] 1)
      (𝓝 (13*zeta5 - 3/2*π^2*zeta3 + 17/72*π^4 + 4*π^2*log 2 -
        5/2*π^2 + zeta3 + 12)) := by
  let a := π^2/6
  let b := zeta3
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hi := ht.inv₀ one_ne_zero
  have hL := tendsto_log_one
  have hm := tendsto_hpl_of_head_ne_one (u := [negOne]) (by decide)
  have h01 := tendsto_hpl_of_head_ne_one (u := [zero, one]) (by decide)
  have h0m := tendsto_hpl_of_head_ne_one (u := [zero, negOne]) (by decide)
  have hm1 := tendsto_hpl_of_head_ne_one (u := [negOne, one]) (by decide)
  have hmm := tendsto_hpl_of_head_ne_one (u := [negOne, negOne]) (by decide)
  have h001 := tendsto_hpl_of_head_ne_one (u := [zero, zero, one]) (by decide)
  have h00m := tendsto_hpl_of_head_ne_one (u := [zero, zero, negOne]) (by decide)
  have h011 := tendsto_hpl_of_head_ne_one (u := [zero, one, one]) (by decide)
  have h01m := tendsto_hpl_of_head_ne_one (u := [zero, one, negOne]) (by decide)
  have h0m1 := tendsto_hpl_of_head_ne_one (u := [zero, negOne, one]) (by decide)
  have h0mm := tendsto_hpl_of_head_ne_one (u := [zero, negOne, negOne]) (by decide)
  have hm01 := tendsto_hpl_of_head_ne_one (u := [negOne, zero, one]) (by decide)
  have h0001 := tendsto_hpl_of_head_ne_one (u := [zero, zero, zero, one]) (by decide)
  have h000m := tendsto_hpl_of_head_ne_one (u := [zero, zero, zero, negOne]) (by decide)
  have h0011 := tendsto_hpl_of_head_ne_one (u := [zero, zero, one, one]) (by decide)
  have h001m := tendsto_hpl_of_head_ne_one (u := [zero, zero, one, negOne]) (by decide)
  have h00m1 := tendsto_hpl_of_head_ne_one (u := [zero, zero, negOne, one]) (by decide)
  have h00mm := tendsto_hpl_of_head_ne_one (u := [zero, zero, negOne, negOne]) (by decide)
  have h0101 := tendsto_hpl_of_head_ne_one (u := [zero, one, zero, one]) (by decide)
  have h0m01 := tendsto_hpl_of_head_ne_one (u := [zero, negOne, zero, one]) (by decide)
  have hm001 := tendsto_hpl_of_head_ne_one (u := [negOne, zero, zero, one]) (by decide)
  have h00001 := tendsto_hpl_of_head_ne_one (u := [zero, zero, zero, zero, one]) (by decide)
  have h0000m := tendsto_hpl_of_head_ne_one (u := [zero, zero, zero, zero, negOne]) (by decide)
  have h00011 := tendsto_hpl_of_head_ne_one (u := [zero, zero, zero, one, one]) (by decide)
  have h0001m := tendsto_hpl_of_head_ne_one (u := [zero, zero, zero, one, negOne]) (by decide)
  have h000m1 := tendsto_hpl_of_head_ne_one (u := [zero, zero, zero, negOne, one]) (by decide)
  have h000mm := tendsto_hpl_of_head_ne_one (u := [zero, zero, zero, negOne, negOne]) (by decide)
  have h00101 := tendsto_hpl_of_head_ne_one (u := [zero, zero, one, zero, one]) (by decide)
  have h00m01 := tendsto_hpl_of_head_ne_one (u := [zero, zero, negOne, zero, one]) (by decide)
  have h01001 := tendsto_hpl_of_head_ne_one (u := [zero, one, zero, zero, one]) (by decide)
  have h0m001 := tendsto_hpl_of_head_ne_one (u := [zero, negOne, zero, zero, one]) (by decide)
  have hC0 :=
    (((((((((((((((((hL.pow 4).mul ht).const_mul ((-5 / 12))).add (((hL.pow 3).mul ht).const_mul
    ((17 / 6)))).add ((((tendsto_i2P2Ul_H1_pow_mul_log 1).mul (hL.pow 1)).mul ht).const_mul
    ((-4)))).add (((hL.pow 2).mul ht).const_mul (((1 / 2) * ((-11) + (4 * a)))))).add
    (((tendsto_i2P2Ul_H1_pow_mul_log 1).mul ht).const_mul ((-4)))).add (((hL.pow 1).mul
    ht).const_mul ((((-3) + (4 * a)) + (8 * b))))).add (ht.const_mul (((-4) * (((-3) + ((-2) * b))
    + (2 * a)))))).add (((tendsto_i2P2Ul_H1_pow_mul_log 1).mul (hL.pow 3)).const_mul ((5 /
    6)))).add (((tendsto_i2P2Ul_H1_pow_mul_log 2).mul (hL.pow 2)).const_mul (2))).add
    (((tendsto_i2P2Ul_H1_pow_mul_log 1).mul (hL.pow 2)).const_mul ((-5)))).add ((hL.pow
    3).const_mul ((2 / 3)))).add (((tendsto_i2P2Ul_H1_pow_mul_log 1).mul (hL.pow 1)).const_mul
    (((-4) * ((-1) + a))))).add ((hL.pow 2).const_mul ((-3)))).add ((tendsto_i2P2Ul_H1_pow_mul_log
    1).const_mul (((-4) * ((-1) + (4 * b)))))).add ((hL.pow 1).const_mul (((-9) + ((-4) * a)))))
  have hC1 :=
    (((((((((((((((((hL.pow 3).mul ht).const_mul ((2 / 3))).add (((hL.pow 2).mul ht).const_mul
    ((-7 / 2)))).add (((tendsto_i2P2Ul_H1_pow_mul_log 1).mul ht).const_mul (4))).add (((hL.pow
    1).mul ht).const_mul (((-2) * ((-5) + (2 * a)))))).add (ht.const_mul ((((-9) + ((-8) * b)) +
    (4 * a))))).add ((hL.pow 2).const_mul ((-2)))).add ((tendsto_i2P2Ul_H1_pow_mul_log
    1).const_mul ((-8)))).add ((hL.pow 1).const_mul (16))).add ((tendsto_const_nhds (x := (1 :
    ℝ))).const_mul ((8 * a)))).add (((hL.pow 3).mul hi).const_mul ((-2 / 3)))).add (((hL.pow
    2).mul hi).const_mul ((3 / 2)))).add (((tendsto_i2P2Ul_H1_pow_mul_log 1).mul hi).const_mul
    (4))).add (((hL.pow 1).mul hi).const_mul ((2 * (3 + (2 * a)))))).add (hi.const_mul (((9 + (4 *
    a)) + (8 * b))))).mul hm)
  have hC2 :=
    (((((((((((hL.pow 2).mul ht).const_mul (4)).add (((hL.pow 1).mul ht).const_mul (8))).add
    (ht.const_mul (4))).add ((hL.pow 3).const_mul ((-4 / 3)))).add
    (((tendsto_i2P2Ul_H1_pow_mul_log 1).mul (hL.pow 1)).const_mul ((-12)))).add ((hL.pow
    2).const_mul (15))).add ((hL.pow 1).const_mul ((4 * ((-3) + (2 * a)))))).add
    ((tendsto_const_nhds (x := (1 : ℝ))).const_mul ((4 * ((-1) + (4 * b)))))).mul h01)
  have hC3 :=
    (((((((((((((hL.pow 2).mul ht).const_mul ((1 / 2))).add (((hL.pow 1).mul ht).const_mul
    ((-1)))).add (ht.const_mul (1))).add ((hL.pow 3).const_mul ((4 / 3)))).add ((hL.pow
    2).const_mul ((-5)))).add ((hL.pow 1).const_mul (((-2) * (1 + (4 * a)))))).add
    ((tendsto_const_nhds (x := (1 : ℝ))).const_mul (((-2) * (9 + (8 * b)))))).add (((hL.pow 2).mul
    hi).const_mul ((3 / 2)))).add (((hL.pow 1).mul hi).const_mul (3))).add (hi.const_mul (3))).mul
    h0m)
  have hC4 :=
    (((hL.pow 1).const_mul (16)).mul hm1)
  have hC5 :=
    ((((((((((hL.pow 2).mul ht).const_mul ((-1))).add (((hL.pow 1).mul ht).const_mul (2))).add
    (ht.const_mul ((-2)))).add ((hL.pow 1).const_mul (4))).add (((hL.pow 2).mul hi).const_mul
    (1))).add (((hL.pow 1).mul hi).const_mul (2))).add (hi.const_mul (2))).mul hmm)
  have hC6 :=
    (((((((((hL.pow 1).mul ht).const_mul ((-8))).add (ht.const_mul ((-8)))).add ((hL.pow
    2).const_mul (2))).add ((tendsto_i2P2Ul_H1_pow_mul_log 1).const_mul (16))).add ((hL.pow
    1).const_mul ((-30)))).add ((tendsto_const_nhds (x := (1 : ℝ))).const_mul (((-8) * ((-2) +
    a))))).mul h001)
  have hC7 :=
    (((((hL.pow 2).const_mul ((-5))).add ((hL.pow 1).const_mul (10))).add ((tendsto_const_nhds (x
    := (1 : ℝ))).const_mul ((2 * (1 + (4 * a)))))).mul h00m)
  have hC8 :=
    (((hL.pow 2).const_mul (12)).mul h011)
  have hC9 :=
    ((((((((hL.pow 1).mul ht).const_mul ((-4))).add (ht.const_mul ((-4)))).add
    ((tendsto_const_nhds (x := (1 : ℝ))).const_mul (8))).add (((hL.pow 1).mul hi).const_mul
    (4))).add (hi.const_mul ((-4)))).mul h01m)
  have hC10 :=
    ((((((((hL.pow 1).mul ht).const_mul ((-4))).add (ht.const_mul ((-4)))).add
    ((tendsto_const_nhds (x := (1 : ℝ))).const_mul ((-8)))).add (((hL.pow 1).mul hi).const_mul
    (4))).add (hi.const_mul ((-4)))).mul h0m1)
  have hC11 :=
    ((((hL.pow 2).const_mul ((-2))).add ((tendsto_const_nhds (x := (1 : ℝ))).const_mul
    ((-4)))).mul h0mm)
  have hC12 :=
    ((((((((hL.pow 1).mul ht).const_mul ((-4))).add (ht.const_mul ((-4)))).add
    ((tendsto_const_nhds (x := (1 : ℝ))).const_mul ((-8)))).add (((hL.pow 1).mul hi).const_mul
    (4))).add (hi.const_mul ((-4)))).mul hm01)
  have hC13 :=
    ((((hL.pow 1).const_mul ((-4))).add ((tendsto_const_nhds (x := (1 : ℝ))).const_mul (30))).mul
    h0001)
  have hC14 :=
    ((((hL.pow 1).const_mul (10)).add ((tendsto_const_nhds (x := (1 : ℝ))).const_mul ((-10)))).mul
    h000m)
  have hC15 :=
    (((hL.pow 1).const_mul ((-8))).mul h0011)
  have hC16 :=
    ((((ht.const_mul (8)).add ((hL.pow 1).const_mul ((-8)))).add (hi.const_mul ((-8)))).mul h001m)
  have hC17 :=
    ((((ht.const_mul (8)).add ((hL.pow 1).const_mul ((-8)))).add (hi.const_mul ((-8)))).mul h00m1)
  have hC18 :=
    (((hL.pow 1).const_mul (4)).mul h00mm)
  have hC19 :=
    (((hL.pow 1).const_mul (8)).mul h0101)
  have hC20 :=
    ((((ht.const_mul (8)).add ((hL.pow 1).const_mul ((-8)))).add (hi.const_mul ((-8)))).mul h0m01)
  have hC21 :=
    (((ht.const_mul (8)).add (hi.const_mul ((-8)))).mul hm001)
  have hC22 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul (4)).mul h00001)
  have hC23 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul ((-10))).mul h0000m)
  have hC24 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul ((-24))).mul h00011)
  have hC25 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul (24)).mul h0001m)
  have hC26 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul (24)).mul h000m1)
  have hC27 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul ((-4))).mul h000mm)
  have hC28 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul ((-24))).mul h00101)
  have hC29 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul (24)).mul h00m01)
  have hC30 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul ((-16))).mul h01001)
  have hC31 :=
    (((tendsto_const_nhds (x := (1 : ℝ))).const_mul (16)).mul h0m001)
  have hs :=
    (((((((((((((((((((((((((((((((hC0.add hC1).add hC2).add hC3).add hC4).add hC5).add hC6).add
    hC7).add hC8).add hC9).add hC10).add hC11).add hC12).add hC13).add hC14).add hC15).add
    hC16).add hC17).add hC18).add hC19).add hC20).add hC21).add hC22).add hC23).add hC24).add
    hC25).add hC26).add hC27).add hC28).add hC29).add hC30).add hC31)
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_pow (by decide : (3 : ℕ) ≠ 0),
    zero_pow (by decide : (4 : ℕ) ≠ 0), zero_mul, mul_zero, add_zero, zero_add,
    pow_one, inv_one, mul_one, one_mul] at hs
  have hh := hs.congr' (f₂ := i2P2Ul_highPrim a b) (by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    unfold i2P2Ul_highPrim
    field_simp [ht.1.ne']
    ring)
  convert hh using 2
  rw [hpl_negOne_at_one]
  rw [hpl_zero_one_at_one]
  rw [hpl_zero_negOne_at_one]
  rw [hpl_zero_zero_one_at_one]
  rw [hpl_zero_zero_negOne_at_one]
  rw [hpl_zero_negOne_one_at_one]
  rw [hpl_zero_negOne_negOne_at_one]
  rw [hpl_negOne_zero_one_at_one]
  rw [hpl_zero_zero_zero_one_at_one]
  rw [hpl_zero_zero_zero_negOne_at_one]
  rw [hpl_zero_zero_zero_zero_one_at_one]
  rw [hpl_zero_zero_zero_zero_negOne_at_one]
  rw [hpl_zero_zero_zero_one_one_at_one]
  rw [hpl_zero_zero_zero_one_negOne_at_one]
  rw [hpl_zero_zero_zero_negOne_one_at_one]
  rw [hpl_zero_zero_zero_negOne_negOne_at_one]
  rw [hpl_zero_zero_one_zero_one_at_one]
  rw [hpl_zero_zero_negOne_zero_one_at_one]
  rw [hpl_zero_one_zero_zero_one_at_one]
  rw [hpl_zero_negOne_zero_zero_one_at_one]
  unfold a b
  ring

end QED.ThreeLoopD
