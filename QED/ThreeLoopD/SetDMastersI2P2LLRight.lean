/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2LLPrimitive
import QED.Polylog.HPLValuesAlt5A
import QED.Polylog.HPLValuesAlt4
import QED.Polylog.HPLValues5
import QED.Polylog.HPLValues4
import QED.Polylog.HPLValues3
import QED.Polylog.HPLRegular

/-!
# Upper endpoint of the antiderivative of the squared log-ratio moment

After collecting the part proportional to H(1), its coefficient times the
integration variable is a polynomial in the variable and its logarithm,
with HPL coefficients finite at one. Each scalar polynomial vanishes at
one. Factoring these scalars into terms with a factor t - 1 or log t
exhibits cancellation of the logarithmic endpoint term.
-/

public section

open Real Set Filter Topology QED.Polylog QED.Polylog.HPL
open QED.Polylog.HPL.Letter

namespace QED.ThreeLoopD

private theorem i2P2LL_tendsto_leading_one (a b : ℝ) :
    Tendsto (fun t => hpl [one] t * i2P2LLPrimitiveLeading a b t) (𝓝[<] 1) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hi := ht.inv₀ one_ne_zero
  have hl := tendsto_log_one
  have hl' : Tendsto (fun t : ℝ => hpl [one] t * log t) (𝓝[<] 1) (𝓝 0) := by
    refine (by simpa using tendsto_log_mul_log_one_sub_one.neg :
      Tendsto (fun t : ℝ => -(log t * log (1 - t))) (𝓝[<] 1) (𝓝 0)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t h
    rw [hpl_one h]
    ring
  have ht' : Tendsto (fun t : ℝ => hpl [one] t * (t - 1)) (𝓝[<] 1) (𝓝 0) := by
    refine (tendsto_mul_log_zero.comp tendsto_one_sub_nhdsLT_one).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t h
    rw [hpl_one h]
    dsimp only [Function.comp_apply]
    ring
  have hm := tendsto_hpl_of_head_ne_one (u := [negOne]) (by decide)
  have h0m := tendsto_hpl_of_head_ne_one (u := [zero, negOne]) (by decide)
  have h00m := tendsto_hpl_of_head_ne_one (u := [zero, zero, negOne]) (by decide)
  let f0 (t : ℝ) : ℝ :=
    (((((6 + ((-3 / 2) * a)) + ((-3 / 2) * b)) + (t * (((-2) + ((1 / 2) * a)) + ((-1 / 2) * b))))
    + ((12 + (4 * t)) * hpl [zero, negOne] t)) + ((24 + ((-8) * t)) * hpl [zero, zero, negOne] t))
  have h0_0 :=
    ((((tendsto_const_nhds (x := (6 : ℝ))).add ((tendsto_const_nhds (x := ((-3 / 2) : ℝ))).mul
    (tendsto_const_nhds (x := (a : ℝ))))).add ((tendsto_const_nhds (x := ((-3 / 2) : ℝ))).mul
    (tendsto_const_nhds (x := (b : ℝ))))).add (ht.mul (((tendsto_const_nhds (x := ((-2) : ℝ))).add
    ((tendsto_const_nhds (x := ((1 / 2) : ℝ))).mul (tendsto_const_nhds (x := (a : ℝ))))).add
    ((tendsto_const_nhds (x := ((-1 / 2) : ℝ))).mul (tendsto_const_nhds (x := (b : ℝ)))))))
  have h0_1 :=
    (((tendsto_const_nhds (x := (12 : ℝ))).add ((tendsto_const_nhds (x := (4 : ℝ))).mul ht)).mul
    h0m)
  have h0_2 :=
    (((tendsto_const_nhds (x := (24 : ℝ))).add ((tendsto_const_nhds (x := ((-8) : ℝ))).mul
    ht)).mul h00m)
  let f1 (t : ℝ) : ℝ :=
    ((((((((((((((-6) + ((-1) * (log t) ^ 2)) + ((-3) * log t)) + ((3 / 2) * b)) + (log t * (t) ^
    2)) + (t * ((4 + ((-1) * a)) + ((-2) * b)))) + ((t) ^ 2 * (2 + ((1 / 2) * b)))) + (((-1 / 3) *
    (log t) ^ 2) * (t) ^ 2)) + (((2 / 3) * t) * (log t) ^ 3)) + (((4 / 3) * t) * (log t) ^ 2)) +
    ((log t * t) * (2 + ((-1) * b)))) + (((12 + ((-8) * t)) + ((-4) * (t) ^ 2)) * hpl [negOne] t))
    + ((((12 + ((-16) * t)) + (4 * (t) ^ 2)) + (((-8) * log t) * t)) * hpl [zero, negOne] t)) +
    ((16 * t) * hpl [zero, zero, negOne] t))
  have h1_0 :=
    (((((((((((tendsto_const_nhds (x := ((-6) : ℝ))).add ((tendsto_const_nhds (x := ((-1) :
    ℝ))).mul (hl.pow 2))).add ((tendsto_const_nhds (x := ((-3) : ℝ))).mul hl)).add
    ((tendsto_const_nhds (x := ((3 / 2) : ℝ))).mul (tendsto_const_nhds (x := (b : ℝ))))).add
    (hl.mul (ht.pow 2))).add (ht.mul (((tendsto_const_nhds (x := (4 : ℝ))).add
    ((tendsto_const_nhds (x := ((-1) : ℝ))).mul (tendsto_const_nhds (x := (a : ℝ))))).add
    ((tendsto_const_nhds (x := ((-2) : ℝ))).mul (tendsto_const_nhds (x := (b : ℝ))))))).add
    ((ht.pow 2).mul ((tendsto_const_nhds (x := (2 : ℝ))).add ((tendsto_const_nhds (x := ((1 / 2) :
    ℝ))).mul (tendsto_const_nhds (x := (b : ℝ))))))).add (((tendsto_const_nhds (x := ((-1 / 3) :
    ℝ))).mul (hl.pow 2)).mul (ht.pow 2))).add (((tendsto_const_nhds (x := ((2 / 3) : ℝ))).mul
    ht).mul (hl.pow 3))).add (((tendsto_const_nhds (x := ((4 / 3) : ℝ))).mul ht).mul (hl.pow
    2))).add ((hl.mul ht).mul ((tendsto_const_nhds (x := (2 : ℝ))).add ((tendsto_const_nhds (x :=
    ((-1) : ℝ))).mul (tendsto_const_nhds (x := (b : ℝ)))))))
  have h1_1 :=
    ((((tendsto_const_nhds (x := (12 : ℝ))).add ((tendsto_const_nhds (x := ((-8) : ℝ))).mul
    ht)).add ((tendsto_const_nhds (x := ((-4) : ℝ))).mul (ht.pow 2))).mul hm)
  have h1_2 :=
    (((((tendsto_const_nhds (x := (12 : ℝ))).add ((tendsto_const_nhds (x := ((-16) : ℝ))).mul
    ht)).add ((tendsto_const_nhds (x := (4 : ℝ))).mul (ht.pow 2))).add (((tendsto_const_nhds (x :=
    ((-8) : ℝ))).mul hl).mul ht)).mul h0m)
  have h1_3 :=
    (((tendsto_const_nhds (x := (16 : ℝ))).mul ht).mul h00m)
  have h0 := (h0_0.add h0_1).add h0_2
  have h1 := ((h1_0.add h1_1).add h1_2).add h1_3
  have h := hi.mul ((ht'.mul h0).add (hl'.mul h1))
  simp only [zero_mul, add_zero, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
  change t⁻¹ * (hpl [one] t * (t - 1) * f0 t + hpl [one] t * log t * f1 t) = _
  unfold f0 f1 i2P2LLPrimitiveLeading
  field_simp [ht.1.ne']
  ring

/-- Limit of the primitive as the integration variable approaches one from below. -/
theorem tendsto_i2P2LLPrimitive_one :
    Tendsto (i2P2LLPrimitive (12 * zeta3) (2 * π ^ 2 / 3)) (𝓝[<] 1)
      (𝓝 (75 / 2 * zeta5 - 5 / 2 * π ^ 2 * zeta3 - π ^ 4 / 18 + 2 * zeta3 +
        π ^ 2 / 3 + 4 * π ^ 2 * log 2 - 6)) := by
  let a := 12 * zeta3
  let b := 2 * π ^ 2 / 3
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hl := tendsto_log_one
  have hm := tendsto_hpl_of_head_ne_one (u := [negOne]) (by decide)
  have h01 := tendsto_hpl_of_head_ne_one (u := [zero, one]) (by decide)
  have h0m := tendsto_hpl_of_head_ne_one (u := [zero, negOne]) (by decide)
  have hm1 := tendsto_hpl_of_head_ne_one (u := [negOne, one]) (by decide)
  have h001 := tendsto_hpl_of_head_ne_one (u := [zero, zero, one]) (by decide)
  have h00m := tendsto_hpl_of_head_ne_one (u := [zero, zero, negOne]) (by decide)
  have h01m := tendsto_hpl_of_head_ne_one (u := [zero, one, negOne]) (by decide)
  have h0m1 := tendsto_hpl_of_head_ne_one (u := [zero, negOne, one]) (by decide)
  have h0001 := tendsto_hpl_of_head_ne_one (u := [zero, zero, zero, one]) (by decide)
  have h001m := tendsto_hpl_of_head_ne_one (u := [zero, zero, one, negOne]) (by decide)
  have h00m1 := tendsto_hpl_of_head_ne_one (u := [zero, zero, negOne, one]) (by decide)
  have h010m := tendsto_hpl_of_head_ne_one (u := [zero, one, zero, negOne]) (by decide)
  have h00001 := tendsto_hpl_of_head_ne_one (u := [zero, zero, zero, zero, one]) (by decide)
  have h0001m := tendsto_hpl_of_head_ne_one (u := [zero, zero, zero, one, negOne]) (by decide)
  have h000m1 := tendsto_hpl_of_head_ne_one (u := [zero, zero, zero, negOne, one]) (by decide)
  have h0010m := tendsto_hpl_of_head_ne_one (u := [zero, zero, one, zero, negOne]) (by decide)
  have h0_0 :=
    (((((hl.pow 3).add ((tendsto_const_nhds (x := (3 : ℝ))).mul (hl.pow 2))).add
    ((tendsto_const_nhds (x := (6 : ℝ))).mul hl)).add (((tendsto_const_nhds (x := ((-3 / 2) :
    ℝ))).mul hl).mul (tendsto_const_nhds (x := (b : ℝ))))).add (ht.mul (((((((((tendsto_const_nhds
    (x := ((-6) : ℝ))).add ((tendsto_const_nhds (x := (4 : ℝ))).mul hl)).add ((tendsto_const_nhds
    (x := (5 : ℝ))).mul (hl.pow 2))).add ((tendsto_const_nhds (x := ((-3 / 2) : ℝ))).mul
    (tendsto_const_nhds (x := (b : ℝ))))).add ((tendsto_const_nhds (x := ((-1 / 3) : ℝ))).mul
    (hl.pow 4))).add ((tendsto_const_nhds (x := ((3 / 2) : ℝ))).mul (tendsto_const_nhds (x := (a :
    ℝ))))).add (hl.mul (tendsto_const_nhds (x := (b : ℝ))))).add (((tendsto_const_nhds (x := ((1 /
    2) : ℝ))).mul hl).mul (tendsto_const_nhds (x := (a : ℝ))))).add (((tendsto_const_nhds (x :=
    ((1 / 2) : ℝ))).mul (tendsto_const_nhds (x := (b : ℝ)))).mul (hl.pow 2)))))
  have h2_0 :=
    (((((tendsto_const_nhds (x := ((-12) : ℝ))).mul hl).add ((tendsto_const_nhds (x := ((-4) :
    ℝ))).mul (hl.pow 2))).add (ht.mul (((tendsto_const_nhds (x := ((-12) : ℝ))).mul hl).add
    ((tendsto_const_nhds (x := ((-4) : ℝ))).mul (hl.pow 2))))).mul hm)
  have h2_1 :=
    (((((((tendsto_const_nhds (x := ((-4) : ℝ))).add ((tendsto_const_nhds (x := ((-16) : ℝ))).mul
    hl)).add ((tendsto_const_nhds (x := ((-4) : ℝ))).mul (hl.pow 2))).add ((tendsto_const_nhds (x
    := ((-2) : ℝ))).mul (hl.pow 3))).add ((tendsto_const_nhds (x := (2 : ℝ))).mul
    (tendsto_const_nhds (x := (b : ℝ))))).add (hl.mul (tendsto_const_nhds (x := (b : ℝ))))).mul
    h01)
  have h2_2 :=
    ((((tendsto_const_nhds (x := (12 : ℝ))).add ((tendsto_const_nhds (x := ((-4) : ℝ))).mul
    hl)).add (ht.mul (((tendsto_const_nhds (x := (12 : ℝ))).add ((tendsto_const_nhds (x := (4 :
    ℝ))).mul (hl.pow 2))).add ((tendsto_const_nhds (x := (16 : ℝ))).mul hl)))).mul h0m)
  have h2_3 :=
    (((tendsto_const_nhds (x := (16 : ℝ))).mul hl).mul hm1)
  have h2_4 :=
    (((((tendsto_const_nhds (x := (16 : ℝ))).add ((tendsto_const_nhds (x := ((-1) : ℝ))).mul
    (tendsto_const_nhds (x := (b : ℝ))))).add ((tendsto_const_nhds (x := (6 : ℝ))).mul (hl.pow
    2))).add ((tendsto_const_nhds (x := (8 : ℝ))).mul hl)).mul h001)
  have h2_5 :=
    (((tendsto_const_nhds (x := (16 : ℝ))).add (ht.mul ((tendsto_const_nhds (x := ((-24) :
    ℝ))).add ((tendsto_const_nhds (x := ((-8) : ℝ))).mul hl)))).mul h00m)
  have h2_6 :=
    ((((tendsto_const_nhds (x := (8 : ℝ))).mul (hl.pow 2)).add ((tendsto_const_nhds (x := (16 :
    ℝ))).mul hl)).mul h01m)
  have h2_7 :=
    ((((tendsto_const_nhds (x := ((-16) : ℝ))).add ((tendsto_const_nhds (x := (8 : ℝ))).mul
    (hl.pow 2))).add ((tendsto_const_nhds (x := (16 : ℝ))).mul hl)).mul h0m1)
  have h2_8 :=
    (((tendsto_const_nhds (x := ((-8) : ℝ))).add ((tendsto_const_nhds (x := ((-12) : ℝ))).mul
    hl)).mul h0001)
  have h2_9 :=
    (((tendsto_const_nhds (x := ((-32) : ℝ))).add ((tendsto_const_nhds (x := ((-24) : ℝ))).mul
    hl)).mul h001m)
  have h2_10 :=
    (((tendsto_const_nhds (x := ((-32) : ℝ))).add ((tendsto_const_nhds (x := ((-24) : ℝ))).mul
    hl)).mul h00m1)
  have h2_11 :=
    (((tendsto_const_nhds (x := ((-16) : ℝ))).add ((tendsto_const_nhds (x := ((-8) : ℝ))).mul
    hl)).mul h010m)
  have h2_12 :=
    ((tendsto_const_nhds (x := (12 : ℝ))).mul h00001)
  have h2_13 :=
    ((tendsto_const_nhds (x := (24 : ℝ))).mul h0001m)
  have h2_14 :=
    ((tendsto_const_nhds (x := (24 : ℝ))).mul h000m1)
  have h2_15 :=
    ((tendsto_const_nhds (x := (8 : ℝ))).mul h0010m)
  have h :=
    (h0_0.add (i2P2LL_tendsto_leading_one a b)).add (((((((((((((((h2_0.add h2_1).add h2_2).add
    h2_3).add h2_4).add h2_5).add h2_6).add h2_7).add h2_8).add h2_9).add h2_10).add h2_11).add
    h2_12).add h2_13).add h2_14).add h2_15)
  change Tendsto (i2P2LLPrimitive a b) _ _ at h
  convert h using 2
  norm_num
  rw [hpl_zero_one_at_one]
  rw [hpl_zero_negOne_at_one]
  rw [hpl_zero_zero_one_at_one]
  rw [hpl_zero_zero_negOne_at_one]
  rw [hpl_zero_negOne_one_at_one]
  rw [hpl_zero_zero_zero_one_at_one]
  rw [hpl_zero_zero_one_negOne_at_one]
  rw [hpl_zero_zero_negOne_one_at_one]
  rw [hpl_zero_one_zero_negOne_at_one]
  rw [hpl_zero_zero_zero_zero_one_at_one]
  rw [hpl_zero_zero_zero_one_negOne_at_one]
  rw [hpl_zero_zero_zero_negOne_one_at_one]
  rw [hpl_zero_zero_one_zero_negOne_at_one]
  dsimp only [a, b]
  ring

end QED.ThreeLoopD
