/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadR1Elem
import QED.ThreeLoopD.SetDMastersI12RestBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Set (d), master I₁₂: the subtracted power integral on the positive strip

On ((0,1)) the subtracted Mellin kernel and its primitive have simple
endpoint bounds. Integration by parts leaves one ordinary beta integral.
-/

public section

open Set Filter MeasureTheory Complex
open scoped Topology

namespace QED.ThreeLoopD

/-- The subtracted scalar power after the positive Mellin substitution. -/
@[expose] noncomputable def i12HSF1PosPower (ε : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (-ε - 1) *
    ((((1 - t : ℝ) : ℂ) ^ (2 : ℂ)) -
      (((1 - t : ℝ) : ℂ) ^ (2 * ε - 1)) * ((1 + t : ℝ) : ℂ))

private noncomputable def i12HSF1PosBoundary (ε : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (-ε) * ((((1 - t : ℝ) : ℂ) ^ (2 : ℂ)) - ((1 - t : ℝ) : ℂ) ^ (2 * ε))

private theorem i12HSF1Pos_power_diff {a : ℂ} (ha : 1 < a.re) {y : ℝ}
    (hy : 0 < y) (hy₁ : y ≤ 1) : ‖(y : ℂ) ^ a - 1‖ ≤ ‖a‖ * (1 - y) := by
  have ha' : 0 < (a - 1).re := by simp; linarith
  have he := i12_cpow_sub_eq (1 : ℝ) y ha' 0
  simp only [mul_zero, sub_zero, ofReal_one, one_cpow] at he
  rw [norm_sub_rev, he]
  have h := i12_norm_int_le (M := 1) hy₁ (w := a)
    (f := fun u : ℝ => (u : ℂ) ^ (a - 1)) (fun u hu => by
      have h := hy.trans hu.1
      rw [norm_cpow_eq_rpow_re_of_pos h]
      exact Real.rpow_le_one h.le hu.2 ha'.le)
  simpa only [mul_one] using h

private theorem i12HSF1Pos_power_integrable {ε : ℂ} (h0 : 0 < ε.re) (h1 : ε.re < 1 / 2) :
    IntegrableOn (i12HSF1PosPower ε) (Ioo 0 1) := by
  have ha : 0 < (1 - ε).re := by simp; linarith
  have hb : 0 < (2 * ε).re := by simp; linarith
  obtain ⟨hi, -⟩ := i12HS_beta_sub_one ha hb
  rw [show 1 - ε - 1 = -ε by ring] at hi
  have hm : Measurable (i12HSF1PosPower ε) := by unfold i12HSF1PosPower; fun_prop
  refine (hi.norm.const_mul (‖3 - 2 * ε‖ + 1)).mono' hm.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_)
  have hv := sub_pos.mpr ht.2
  have hn := ofReal_ne_zero.mpr hv.ne'
  have ha' : 1 < (3 - 2 * ε).re := by simp; linarith
  have hP : ((1 - t : ℝ) : ℂ) ^ (2 : ℂ) =
      ((1 - t : ℝ) : ℂ) ^ (2 * ε - 1) * ((1 - t : ℝ) : ℂ) ^ (3 - 2 * ε) := by
    rw [← cpow_add _ _ hn]
    congr 1
    ring
  have hB : ‖((1 - t : ℝ) : ℂ) ^ (3 - 2 * ε) - ((1 + t : ℝ) : ℂ)‖ ≤
      (‖3 - 2 * ε‖ + 1) * t := by
    rw [ofReal_add, ofReal_one, ← sub_sub]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_real, Real.norm_of_nonneg ht.1.le]
    have h := i12HSF1Pos_power_diff ha' hv (by linarith [ht.1] : 1 - t ≤ 1)
    linarith
  unfold i12HSF1PosPower
  rw [hP, ← mul_sub, ← mul_assoc, norm_mul, norm_mul]
  simp only [norm_mul, norm_cpow_eq_rpow_re_of_pos ht.1, norm_cpow_eq_rpow_re_of_pos hv,
    neg_re, sub_re, one_re]
  calc
    _ ≤ t ^ (-ε.re - 1) * (1 - t) ^ ((2 * ε).re - 1) * ((‖3 - 2 * ε‖ + 1) * t) :=
      mul_le_mul_of_nonneg_left hB
        (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg hv.le _))
    _ = _ := by
      rw [show t ^ (-ε.re) = t ^ (-ε.re - 1) * t by
        rw [← Real.rpow_add_one ht.1.ne', sub_add_cancel]]
      ring

private theorem i12HSF1Pos_boundary_bound {ε : ℂ} (h1 : ε.re < 1 / 2) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖i12HSF1PosBoundary ε t‖ ≤ ‖2 - 2 * ε‖ * (t ^ (1 - ε.re) * (1 - t) ^ (2 * ε).re) := by
  have hv := sub_pos.mpr ht.2
  have hn := ofReal_ne_zero.mpr hv.ne'
  have ha : 1 < (2 - 2 * ε).re := by simp; linarith
  have hP : ((1 - t : ℝ) : ℂ) ^ (2 : ℂ) =
      ((1 - t : ℝ) : ℂ) ^ (2 * ε) * ((1 - t : ℝ) : ℂ) ^ (2 - 2 * ε) := by
    rw [← cpow_add _ _ hn, add_sub_cancel]
  unfold i12HSF1PosBoundary
  rw [hP, ← mul_sub_one, ← mul_assoc, norm_mul, norm_mul]
  simp only [norm_cpow_eq_rpow_re_of_pos ht.1, norm_cpow_eq_rpow_re_of_pos hv, neg_re]
  have h := i12HSF1Pos_power_diff ha hv (by linarith [ht.1] : 1 - t ≤ 1)
  have he : 1 - (1 - t) = t := by ring
  rw [he] at h
  calc
    _ ≤ t ^ (-ε.re) * (1 - t) ^ (2 * ε).re * (‖2 - 2 * ε‖ * t) :=
      mul_le_mul_of_nonneg_left h
        (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg hv.le _))
    _ = _ := by rw [show 1 - ε.re = -ε.re + 1 by ring, Real.rpow_add_one ht.1.ne']; ring

private theorem i12HSF1Pos_boundary_limits {ε : ℂ} (h0 : 0 < ε.re) (h1 : ε.re < 1 / 2) :
    Tendsto (i12HSF1PosBoundary ε) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (i12HSF1PosBoundary ε) (𝓝[<] 1) (𝓝 0) := by
  let b : ℝ → ℝ := fun t => ‖2 - 2 * ε‖ * (t ^ (1 - ε.re) * (1 - t) ^ (2 * ε).re)
  have hA : 0 < 1 - ε.re := by linarith
  have hB : 0 < (2 * ε).re := by simp; linarith
  have hbc : Continuous b := by
    refine continuous_const.mul ((Real.continuous_rpow_const hA.le).mul ?_)
    exact (Real.continuous_rpow_const hB.le).comp (continuous_const.sub continuous_id)
  have hb0 : b 0 = 0 := by simp [b, Real.zero_rpow hA.ne']
  have hb1 : b 1 = 0 := by
    dsimp only [b]
    rw [sub_self, Real.zero_rpow hB.ne', mul_zero, mul_zero]
  constructor
  · have hb := (hbc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [hb0] at hb
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact i12HSF1Pos_boundary_bound h1 ht
  · have hb := (hbc.continuousAt (x := 1)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
    rw [hb1] at hb
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact i12HSF1Pos_boundary_bound h1 ht

private theorem i12HSF1Pos_boundary_deriv {ε : ℂ} (h0 : 0 < ε.re) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (i12HSF1PosBoundary ε)
      ((-ε) * i12HSF1PosPower ε t - 2 * ((t : ℂ) ^ (-ε) * ((1 - t : ℝ) : ℂ))) t := by
  have hv := sub_pos.mpr ht.2
  have hε : ε ≠ 0 := fun h => by simp [h] at h0
  have hε' : 2 * ε ≠ 0 := mul_ne_zero (by norm_num) hε
  have hT := hasDerivAt_ofReal_cpow_const ht.1.ne' (neg_ne_zero.mpr hε)
  have hV : HasDerivAt (fun y : ℝ => 1 - y) (-1) t := by
    simpa only [id_eq] using (hasDerivAt_id t).const_sub 1
  have d₂ := (hasDerivAt_ofReal_cpow_const hv.ne' (show (2 : ℂ) ≠ 0 by norm_num)).scomp t hV
  have dₑ := (hasDerivAt_ofReal_cpow_const hv.ne' hε').scomp t hV
  refine (hT.mul (d₂.sub dₑ)).congr_deriv ?_
  dsimp only [Pi.sub_apply, Function.comp_apply]
  simp only [Complex.real_smul, ofReal_neg, ofReal_one,
    i12HSF1PosPower, ofReal_add, ofReal_sub, show (2 : ℂ) - 1 = 1 by norm_num, cpow_one]
  have he₁ : (t : ℂ) ^ (-ε) = (t : ℂ) ^ (-ε - 1) * (t : ℂ) := by
    simpa only [sub_add_cancel, cpow_one] using
      cpow_add (-ε - 1) 1 (ofReal_ne_zero.mpr ht.1.ne')
  have he₂ : (1 - (t : ℂ)) ^ (2 * ε) = (1 - (t : ℂ)) ^ (2 * ε - 1) * (1 - (t : ℂ)) := by
    have hn : (1 - (t : ℂ)) ≠ 0 := by exact_mod_cast hv.ne'
    simpa only [sub_add_cancel, cpow_one] using cpow_add (2 * ε - 1) 1 hn
  rw [he₂, he₁]
  ring

/-- The convergent power difference on the strip (0<operatorname{Re}epsilon<1/2). -/
theorem integral_i12HSF1PosPower {ε : ℂ} (h0 : 0 < ε.re) (h1 : ε.re < 1 / 2) :
    IntegrableOn (i12HSF1PosPower ε) (Ioo 0 1) ∧
    (∫ t in Ioo (0 : ℝ) 1, i12HSF1PosPower ε t) = -2 * i12HSBeta (1 - ε) 2 / ε := by
  have hε : ε ≠ 0 := fun h => by simp [h] at h0
  have ha : 0 < (1 - ε).re := by simp; linarith
  obtain ⟨hi, hv⟩ := i12HS_beta_sub_one ha (show 0 < (2 : ℂ).re by norm_num)
  rw [show 1 - ε - 1 = -ε by ring, show (2 : ℂ) - 1 = 1 by norm_num] at hi hv
  simp only [cpow_one] at hi hv
  have hg := i12HSF1Pos_power_integrable h0 h1
  obtain ⟨hL, hR⟩ := i12HSF1Pos_boundary_limits h0 h1
  have hI : IntervalIntegrable (fun t : ℝ => (-ε) * i12HSF1PosPower ε t -
      2 * ((t : ℂ) ^ (-ε) * ((1 - t : ℝ) : ℂ))) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      ((hg.const_mul _).sub (hi.const_mul _))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun t ht => i12HSF1Pos_boundary_deriv h0 ht) hI hL hR
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_sub (hg.const_mul _) (hi.const_mul _), integral_const_mul, integral_const_mul,
    hv, sub_zero] at h
  refine ⟨hg, ?_⟩
  apply (eq_div_iff hε).2
  linear_combination -h

end QED.ThreeLoopD
