/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2LLPrimitive

/-!
# Lower endpoint of the antiderivative of the squared log-ratio moment

At zero the polynomial in log t that occurs without a factor t cancels
against the same polynomial multiplied by H(1; t) / t. The difference
1 - H(1; t) / t is of order t. The remaining nonconstant contributions
vanish by a square-root bound against arbitrary powers of the logarithm.
-/

public section

open Real Set Filter Topology QED.Polylog QED.Polylog.HPL
open QED.Polylog.HPL.Letter

namespace QED.ThreeLoopD

private theorem i2P2LL_tendsto_log_mul {f : ℝ → ℝ} {C : ℝ}
    (hf : ∀ t ∈ Ioc (0 : ℝ) (1 / 2), |f t| ≤ C * t ^ (1 / 2 : ℝ)) (n : ℕ) :
    Tendsto (fun t => log t ^ n * f t) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨D, hD, hL⟩ := abs_log_pow_le n (δ := 1 / 4) (by norm_num)
  refine tendsto_zero_of_abs_le_rpow (C := D * C) (r := 1 / 4) (b := 1 / 2)
    (by norm_num) (by norm_num) fun t ht => ?_
  rw [abs_mul, abs_pow]
  calc
    _ ≤ (D * t ^ (-(1 / 4) : ℝ)) * (C * t ^ (1 / 2 : ℝ)) :=
      mul_le_mul (hL t ⟨ht.1, ht.2.trans (by norm_num)⟩) (hf t ht) (abs_nonneg _)
        ((mul_nonneg hD (rpow_nonneg ht.1.le _)))
    _ = (D * C) * (t ^ (-(1 / 4) : ℝ) * t ^ (1 / 2 : ℝ)) := by ring
    _ = _ := by rw [← rpow_add ht.1]; norm_num

private theorem i2P2LL_tendsto_hpl_log_mul (w : List Letter) (hw : ¬AllZero w) (n : ℕ) :
    Tendsto (fun t => log t ^ n * hpl w t) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, -, h⟩ := abs_hpl_le_sqrt hw (b := 1 / 2) (by norm_num)
  exact i2P2LL_tendsto_log_mul h n

private theorem i2P2LL_self_le_sqrt {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (1 / 2)) :
    t ≤ t ^ (1 / 2 : ℝ) := by
  conv_lhs => rw [← rpow_one t]
  exact rpow_le_rpow_of_exponent_ge ht.1 (ht.2.trans (by norm_num)) (by norm_num)

private theorem i2P2LL_tendsto_t_log_mul (n : ℕ) :
    Tendsto (fun t : ℝ => log t ^ n * t) (𝓝[>] 0) (𝓝 0) := by
  refine i2P2LL_tendsto_log_mul (C := 1) (fun t ht => ?_) n
  rw [one_mul, abs_of_pos ht.1]
  exact i2P2LL_self_le_sqrt ht

private theorem i2P2LL_log_ratio_tendsto :
    Tendsto (fun t : ℝ => hpl [one] t * t⁻¹) (𝓝[>] 0) (𝓝 1) := by
  refine (by simpa using tendsto_log_one_sub_div_zero'.neg :
    Tendsto (fun t : ℝ => -(log (1 - t) / t)) (𝓝[>] 0) (𝓝 1)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  rw [hpl_one ht, div_eq_mul_inv, neg_mul]

private theorem i2P2LL_tendsto_ratio_log_mul (n : ℕ) :
    Tendsto (fun t : ℝ => log t ^ n * (1 - hpl [one] t * t⁻¹)) (𝓝[>] 0) (𝓝 0) := by
  refine i2P2LL_tendsto_log_mul (C := 2) (fun t ht => ?_) n
  have ht0 := ht.1
  have ht1 : t < 1 := ht.2.trans_lt (by norm_num)
  have hc : 0 < 1 - t := sub_pos.mpr ht1
  have h := log_le_sub_one_of_pos hc
  have h' := one_sub_inv_le_log_of_pos hc
  have hlow : 1 ≤ hpl [one] t * t⁻¹ := by
    rw [hpl_one ⟨ht0, ht1⟩, ← div_eq_mul_inv, le_div_iff₀ ht0]
    linarith
  have he : (1 - t)⁻¹ - 1 = t / (1 - t) := by field_simp; ring
  have hup : hpl [one] t * t⁻¹ ≤ 1 + 2 * t := by
    rw [hpl_one ⟨ht0, ht1⟩, ← div_eq_mul_inv, div_le_iff₀ ht0]
    have hlog : -log (1 - t) ≤ t / (1 - t) := by rw [← he]; linarith
    refine hlog.trans ((div_le_iff₀ hc).2 ?_)
    nlinarith only [mul_nonneg (sq_nonneg t) (show 0 ≤ 1 - 2 * t by linarith [ht.2])]
  rw [abs_of_nonpos (sub_nonpos.mpr hlow)]
  exact (show -(1 - hpl [one] t * t⁻¹) ≤ 2 * t by linarith).trans
    (mul_le_mul_of_nonneg_left (i2P2LL_self_le_sqrt ht) (by norm_num))

/-- Limit of the primitive as the integration variable approaches zero from above. -/
theorem tendsto_i2P2LLPrimitive_zero (a b : ℝ) :
    Tendsto (i2P2LLPrimitive a b) (𝓝[>] 0) (𝓝 (3 / 2 * a + 3 / 2 * b - 6)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hh1 := tendsto_hpl_zero (w := [one]) (by decide)
  have hr := i2P2LL_log_ratio_tendsto
  have hm := i2P2LL_tendsto_hpl_log_mul [negOne] (by decide)
  have h01 := i2P2LL_tendsto_hpl_log_mul [zero, one] (by decide)
  have h0m := i2P2LL_tendsto_hpl_log_mul [zero, negOne] (by decide)
  have hm1 := i2P2LL_tendsto_hpl_log_mul [negOne, one] (by decide)
  have h001 := i2P2LL_tendsto_hpl_log_mul [zero, zero, one] (by decide)
  have h00m := i2P2LL_tendsto_hpl_log_mul [zero, zero, negOne] (by decide)
  have h01m := i2P2LL_tendsto_hpl_log_mul [zero, one, negOne] (by decide)
  have h0m1 := i2P2LL_tendsto_hpl_log_mul [zero, negOne, one] (by decide)
  have h0001 := i2P2LL_tendsto_hpl_log_mul [zero, zero, zero, one] (by decide)
  have h001m := i2P2LL_tendsto_hpl_log_mul [zero, zero, one, negOne] (by decide)
  have h00m1 := i2P2LL_tendsto_hpl_log_mul [zero, zero, negOne, one] (by decide)
  have h010m := i2P2LL_tendsto_hpl_log_mul [zero, one, zero, negOne] (by decide)
  have h00001 := i2P2LL_tendsto_hpl_log_mul [zero, zero, zero, zero, one] (by decide)
  have h0001m := i2P2LL_tendsto_hpl_log_mul [zero, zero, zero, one, negOne] (by decide)
  have h000m1 := i2P2LL_tendsto_hpl_log_mul [zero, zero, zero, negOne, one] (by decide)
  have h0010m := i2P2LL_tendsto_hpl_log_mul [zero, zero, one, zero, negOne] (by decide)
  have h1 := i2P2LL_tendsto_hpl_log_mul [one] (by decide)
  have hl0 :=
    hr.const_mul (3 / 2 * a + 3 / 2 * b - 6)
  have hl1 :=
    (((i2P2LL_tendsto_ratio_log_mul 3).add ((i2P2LL_tendsto_ratio_log_mul 2).const_mul 3)).add
    ((i2P2LL_tendsto_ratio_log_mul 1).const_mul (6 + ((-3 / 2) * b))))
  have hl2 :=
    (((((i2P2LL_tendsto_t_log_mul 4).const_mul (-1 / 3)).add ((i2P2LL_tendsto_t_log_mul
    2).const_mul (5 + ((1 / 2) * b)))).add ((i2P2LL_tendsto_t_log_mul 1).const_mul ((4 + b) + ((1
    / 2) * a)))).add ((i2P2LL_tendsto_t_log_mul 0).const_mul (((-6) + ((-3 / 2) * b)) + ((3 / 2) *
    a))))
  have hl3 :=
    ((((((((((ht.mul (h1 3)).const_mul (-1 / 3)).add (ht.mul (h1 2))).add ((ht.mul (h1
    1)).const_mul (2 + ((1 / 2) * b)))).add ((ht.mul (h1 0)).const_mul (((-2) + ((1 / 2) * a)) +
    ((-1 / 2) * b)))).add ((h1 4).const_mul (2 / 3))).add ((h1 3).const_mul (4 / 3))).add ((h1
    2).const_mul (2 + ((-1) * b)))).add ((h1 1).const_mul ((4 + ((-1) * a)) + ((-2) * b)))).add
    ((h1 0).const_mul ((8 + ((-1) * b)) + ((-2) * a))))
  have hl4 :=
    (((((ht.mul (hm 2)).const_mul (-4)).add ((ht.mul (hm 1)).const_mul (-12))).add ((hm
    2).const_mul (-4))).add ((hm 1).const_mul (-12)))
  have hl5 :=
    (hh1.mul (((ht.mul (hm 1)).const_mul (-4)).add ((hm 1).const_mul (-8))))
  have hl6 :=
    (hr.mul ((hm 1).const_mul 12))
  have hl7 :=
    (((((h01 3).const_mul (-2)).add ((h01 2).const_mul (-4))).add ((h01 1).const_mul ((-16) +
    b))).add ((h01 0).const_mul ((-4) + (2 * b))))
  have hl8 :=
    ((((((ht.mul (h0m 2)).const_mul 4).add ((ht.mul (h0m 1)).const_mul 16)).add ((ht.mul (h0m
    0)).const_mul 12)).add ((h0m 1).const_mul (-4))).add ((h0m 0).const_mul 12))
  have hl9 :=
    (hh1.mul ((((((ht.mul (h0m 1)).const_mul 4).add ((ht.mul (h0m 0)).const_mul 4)).add ((h0m
    2).const_mul (-8))).add ((h0m 1).const_mul (-16))).add ((h0m 0).const_mul 8)))
  have hl10 :=
    (hr.mul (((h0m 1).const_mul 12).add ((h0m 0).const_mul (-12))))
  have hl11 :=
    ((hm1 1).const_mul 16)
  have hl12 :=
    ((((h001 2).const_mul 6).add ((h001 1).const_mul 8)).add ((h001 0).const_mul (16 + ((-1) *
    b))))
  have hl13 :=
    ((((ht.mul (h00m 1)).const_mul (-8)).add ((ht.mul (h00m 0)).const_mul (-24))).add ((h00m
    0).const_mul 16))
  have hl14 :=
    (hh1.mul ((((ht.mul (h00m 0)).const_mul (-8)).add ((h00m 1).const_mul 16)).add ((h00m
    0).const_mul 32)))
  have hl15 :=
    (hr.mul ((h00m 0).const_mul (-24)))
  have hl16 :=
    (((h01m 2).const_mul 8).add ((h01m 1).const_mul 16))
  have hl17 :=
    ((((h0m1 2).const_mul 8).add ((h0m1 1).const_mul 16)).add ((h0m1 0).const_mul (-16)))
  have hl18 :=
    (((h0001 1).const_mul (-12)).add ((h0001 0).const_mul (-8)))
  have hl19 :=
    (((h001m 1).const_mul (-24)).add ((h001m 0).const_mul (-32)))
  have hl20 :=
    (((h00m1 1).const_mul (-24)).add ((h00m1 0).const_mul (-32)))
  have hl21 :=
    (((h010m 1).const_mul (-8)).add ((h010m 0).const_mul (-16)))
  have hl22 :=
    ((h00001 0).const_mul 12)
  have hl23 :=
    ((h0001m 0).const_mul 24)
  have hl24 :=
    ((h000m1 0).const_mul 24)
  have hl25 :=
    ((h0010m 0).const_mul 8)
  have hl :=
    (((((((((((((((((((((((((hl0.add hl1).add hl2).add hl3).add hl4).add hl5).add hl6).add
    hl7).add hl8).add hl9).add hl10).add hl11).add hl12).add hl13).add hl14).add hl15).add
    hl16).add hl17).add hl18).add hl19).add hl20).add hl21).add hl22).add hl23).add hl24).add
    hl25)
  simp only [mul_zero, add_zero, mul_one] at hl
  refine hl.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  unfold i2P2LLPrimitive i2P2LLPrimitiveElementary i2P2LLPrimitiveLeading i2P2LLPrimitiveRegular
  ring

end QED.ThreeLoopD
