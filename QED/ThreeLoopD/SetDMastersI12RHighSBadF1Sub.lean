/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadF1Mellin
import QED.ThreeLoopD.SetDMastersI12RestBounds
import QED.DimReg.BetaPrime
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Set (d), master `I₁₂`: exact subtraction for `F₁`

After the change `z=t/(1-t)` and integration by parts, the subtraction
in the (F₁) Mellin integral becomes an ordinary beta integral. This verifies
the full regularized expression on the negative regulator strip.
-/

public section

open Set Filter Topology MeasureTheory Complex

namespace QED.ThreeLoopD

/-- The compensating difference for the (U) Mellin integral. -/
@[expose] noncomputable def i12HSF1Sub (ε : ℂ) (z : ℝ) : ℂ :=
  (z : ℂ) ^ (-ε - 1) * ((((z / (1 + z) : ℝ) : ℂ) ^ (1 - ε)) - 1)

private noncomputable def i12HSF1SubUnit (ε : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (-ε - 1) * ((1 - t : ℝ) : ℂ) ^ (ε - 1) * ((t : ℂ) ^ (1 - ε) - 1)

private noncomputable def i12HSF1SubBoundary (ε : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (-ε) * ((1 - t : ℝ) : ℂ) ^ ε * ((t : ℂ) ^ (1 - ε) - 1)

private theorem norm_i12HSF1Sub_diff_le {ε : ℂ} (h0 : ε.re < 0) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖(t : ℂ) ^ (1 - ε) - 1‖ ≤ ‖1 - ε‖ * (1 - t) := by
  let a := 1 - ε
  have ha : 0 < (a - 1).re := by dsimp [a]; simp; linarith
  have e := i12_cpow_sub_eq (1 : ℝ) t ha 0
  simp only [mul_zero, sub_zero, ofReal_one, one_cpow] at e
  change ‖(t : ℂ) ^ a - 1‖ ≤ ‖a‖ * (1 - t)
  rw [norm_sub_rev, e]
  have h := i12_norm_int_le (M := 1) ht.2.le (w := a)
    (f := fun u : ℝ => (u : ℂ) ^ (a - 1)) (fun u hu => by
      have h := ht.1.trans hu.1
      rw [norm_cpow_eq_rpow_re_of_pos h]
      exact Real.rpow_le_one h.le hu.2 ha.le)
  simpa only [mul_one] using h

private theorem i12HSF1SubUnit_integrable {ε : ℂ} (h0 : ε.re < 0) (h1 : -1 < ε.re) :
    IntegrableOn (i12HSF1SubUnit ε) (Ioo 0 1) := by
  have hn : 0 < (-ε).re := by rwa [neg_re, neg_pos]
  have hb : 0 < (1 + ε).re := by simp; linarith
  obtain ⟨hi, -⟩ := i12HS_beta_sub_one hn hb
  rw [show (1 + ε) - 1 = ε by ring] at hi
  have hm : Measurable (i12HSF1SubUnit ε) := by unfold i12HSF1SubUnit; fun_prop
  refine (hi.norm.const_mul ‖1 - ε‖).mono' hm.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_)
  have hu := sub_pos.mpr ht.2
  unfold i12HSF1SubUnit
  simp only [norm_mul, norm_cpow_eq_rpow_re_of_pos ht.1, norm_cpow_eq_rpow_re_of_pos hu,
    neg_re, sub_re, one_re]
  calc
    _ ≤ t ^ (-ε.re - 1) * (1 - t) ^ (ε.re - 1) * (‖1 - ε‖ * (1 - t)) :=
      mul_le_mul_of_nonneg_left (norm_i12HSF1Sub_diff_le h0 ht)
        (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_pos.mpr ht.2).le _))
    _ = _ := by
      rw [show (1 - t) ^ ε.re = (1 - t) ^ (ε.re - 1) * (1 - t) by
        rw [← Real.rpow_add_one hu.ne']; congr 1; ring]
      ring

private theorem i12HSF1SubBoundary_bound {ε : ℂ} (h0 : ε.re < 0) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖i12HSF1SubBoundary ε t‖ ≤ ‖1 - ε‖ * (t ^ (-ε.re) * (1 - t) ^ (ε.re + 1)) := by
  have hx := sub_pos.mpr ht.2
  unfold i12HSF1SubBoundary
  simp only [norm_mul, norm_cpow_eq_rpow_re_of_pos ht.1, norm_cpow_eq_rpow_re_of_pos hx, neg_re]
  calc
    _ ≤ t ^ (-ε.re) * (1 - t) ^ ε.re * (‖1 - ε‖ * (1 - t)) :=
      mul_le_mul_of_nonneg_left (norm_i12HSF1Sub_diff_le h0 ht)
        (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_pos.mpr ht.2).le _))
    _ = _ := by rw [Real.rpow_add_one hx.ne']; ring

private theorem i12HSF1SubBoundary_limits {ε : ℂ} (h0 : ε.re < 0) (h1 : -1 < ε.re) :
    Tendsto (i12HSF1SubBoundary ε) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (i12HSF1SubBoundary ε) (𝓝[<] 1) (𝓝 0) := by
  let b : ℝ → ℝ := fun t => ‖1 - ε‖ * (t ^ (-ε.re) * (1 - t) ^ (ε.re + 1))
  have hE : 0 < -ε.re := neg_pos.mpr h0
  have hF : 0 < ε.re + 1 := by linarith
  have hc : Continuous b := by
    refine continuous_const.mul ((Real.continuous_rpow_const hE.le).mul ?_)
    exact (Real.continuous_rpow_const hF.le).comp (continuous_const.sub continuous_id)
  have hE₀ : b 0 = 0 := by simp [b, Real.zero_rpow hE.ne']
  have hE₁ : b 1 = 0 := by simp [b, Real.zero_rpow hF.ne']
  constructor
  · have hb := (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [hE₀] at hb
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact i12HSF1SubBoundary_bound h0 ht
  · have hb := (hc.continuousAt (x := 1)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
    rw [hE₁] at hb
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact i12HSF1SubBoundary_bound h0 ht

private theorem hasDerivAt_i12HSF1SubBoundary {ε : ℂ} (h0 : ε.re < 0) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (i12HSF1SubBoundary ε)
      ((-ε) * i12HSF1SubUnit ε t +
        (1 - ε) * ((t : ℂ) ^ (-2 * ε) * ((1 - t : ℝ) : ℂ) ^ ε)) t := by
  have hu := sub_pos.mpr ht.2
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
  have hu' : ((1 - t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
  have hε : ε ≠ 0 := fun h => by rw [h, zero_re] at h0; exact (lt_irrefl _ h0)
  have ha : 1 - ε ≠ 0 := fun h => by
    have H := congrArg Complex.re h
    simp at H
    linarith
  have d₁ := hasDerivAt_ofReal_cpow_const ht.1.ne' (neg_ne_zero.mpr hε)
  have ds : HasDerivAt (fun y : ℝ => 1 - y) (-1) t := by
    simpa only [id_eq] using (hasDerivAt_id t).const_sub 1
  have d₂ := (hasDerivAt_ofReal_cpow_const hu.ne' hε).scomp t ds
  have d₃ := (hasDerivAt_ofReal_cpow_const ht.1.ne' ha).sub_const 1
  refine ((d₁.mul d₂).mul d₃).congr_deriv ?_
  simp only [i12HSF1SubUnit, Complex.real_smul, ofReal_neg, ofReal_one, ofReal_sub,
    Function.comp_apply, Pi.mul_apply]
  have htC : (t : ℂ) ^ (-ε) = (t : ℂ) ^ (-ε - 1) * (t : ℂ) := by
    have h := cpow_add (-ε - 1) 1 (ofReal_ne_zero.mpr ht.1.ne')
    simpa only [sub_add_cancel, cpow_one] using h
  have huC : (1 - (t : ℂ)) ^ ε = (1 - (t : ℂ)) ^ (ε - 1) * (1 - (t : ℂ)) := by
    have hh : (1 - (t : ℂ)) ≠ 0 := by exact_mod_cast hu.ne'
    simpa only [sub_add_cancel, cpow_one] using cpow_add (ε - 1) 1 hh
  have hd : (t : ℂ) ^ (-ε) * (t : ℂ) ^ (1 - ε - 1) = (t : ℂ) ^ (-2 * ε) := by
    rw [← cpow_add _ _ ht']
    congr 1
    ring
  calc
    _ = (-ε) * ((t : ℂ) ^ (-ε - 1) * (1 - (t : ℂ)) ^ (ε - 1) *
        ((t : ℂ) ^ (1 - ε) - 1)) +
      (1 - ε) * ((t : ℂ) ^ (-ε) * (t : ℂ) ^ (1 - ε - 1)) * (1 - (t : ℂ)) ^ ε := by
        nth_rw 1 [huC]
        nth_rw 1 [htC]
        ring
    _ = _ := by rw [hd]; ring

/-- The compensating difference has a closed beta integral. -/
theorem i12HSF1_sub_integral {ε : ℂ} (h0 : ε.re < 0) (h1 : -1 < ε.re) :
    IntegrableOn (i12HSF1Sub ε) (Ioi 0) ∧
    (∫ z in Ioi (0 : ℝ), i12HSF1Sub ε z) = (1 - ε) * i12HSBeta (1 - 2 * ε) (1 + ε) / ε := by
  have hε : ε ≠ 0 := fun h => by rw [h, zero_re] at h0; exact lt_irrefl _ h0
  have hB : 0 < (1 - 2 * ε).re := by simp; linarith
  have hC : 0 < (1 + ε).re := by simp; linarith
  obtain ⟨hi, hv⟩ := i12HS_beta_sub_one hB hC
  rw [show (1 - 2 * ε) - 1 = -2 * ε by ring, show (1 + ε) - 1 = ε by ring] at hi hv
  have hsI := i12HSF1SubUnit_integrable h0 h1
  have hDi : IntervalIntegrable (fun t => -ε * i12HSF1SubUnit ε t +
      (1 - ε) * ((t : ℂ) ^ (-2 * ε) * ((1 - t : ℝ) : ℂ) ^ ε)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      ((hsI.const_mul _).add (hi.const_mul _))
  have hL := i12HSF1SubBoundary_limits h0 h1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun _ ht => hasDerivAt_i12HSF1SubBoundary h0 ht) hDi hL.1 hL.2
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_add (hsI.const_mul (-ε)) (hi.const_mul (1 - ε)), integral_const_mul,
    integral_const_mul, hv, sub_self] at h
  have he : (∫ t in Ioo (0 : ℝ) 1, i12HSF1SubUnit ε t) =
      (1 - ε) * i12HSBeta (1 - 2 * ε) (1 + ε) / ε := by
    apply (eq_div_iff hε).2
    linear_combination -h
  have C : (0 : ℝ) < 1 := one_pos
  have hpt : ∀ t ∈ Ioo (0 : ℝ) 1, |DimReg.betaPrimeSubstDeriv 1 t| •
      i12HSF1Sub ε (DimReg.betaPrimeSubst 1 t) = i12HSF1SubUnit ε t := by
    intro t ht
    have e := DimReg.betaPrime_subst_eq (a := -ε) (b := ε) C ht
    have hf : DimReg.betaPrimeSubst 1 t / (1 + DimReg.betaPrimeSubst 1 t) = t := by
      have hp := sub_pos.mpr ht.2
      simp only [DimReg.betaPrimeSubst, one_mul]
      have hP : 0 < 1 + t / (1 - t) := by have := ht.1; positivity
      field_simp [hp.ne', hP.ne']
      ring
    simp only [DimReg.betaPrimeIntegrand, neg_add_cancel, neg_zero, cpow_zero, mul_one, ofReal_one,
      one_cpow] at e
    unfold i12HSF1Sub i12HSF1SubUnit
    rw [hf, ← smul_mul_assoc, e, one_mul]
    push_cast
    rfl
  have hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (DimReg.betaPrimeSubst 1)
      (DimReg.betaPrimeSubstDeriv 1 t) (Ioo 0 1) t := fun _ ht =>
    DimReg.hasDerivWithinAt_betaPrimeSubst C ht
  have hj := DimReg.injOn_betaPrimeSubst C
  have himg := DimReg.image_betaPrimeSubst C
  refine ⟨?_, ?_⟩
  · rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hj]
    exact hsI.congr_fun (fun t ht => (hpt t ht).symm) measurableSet_Ioo
  · rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hj,
      setIntegral_congr_fun measurableSet_Ioo hpt, he]

/-- The subtracted Mellin integral defining the factor `F₁`. -/
@[expose] noncomputable def i12HSF1Reg (ε : ℂ) : ℂ :=
  (2 - 3 * ε) * ∫ z in Ioi (0 : ℝ), (z : ℂ) ^ (-ε - 1) *
    (i12HSUParam ε (i12HSWofZ z) + ((((z / (1 + z) : ℝ) : ℂ) ^ (1 - ε)) - 1) / (1 - ε))

/-- The full regularized factor on the negative regulator strip. -/
theorem i12HSF1_reg_of_re_neg {ε : ℂ} (h0 : ε.re < 0) (h1 : -1 < ε.re) :
    i12HSF1Reg ε = (2 - 3 * ε) *
      (i12HSBeta (1 - ε) (1 + ε) * i12HSBeta (-ε) 3 +
        i12HSBeta (1 - 2 * ε) (1 + ε) / ε) := by
  obtain ⟨hi, hv⟩ := i12HSF1_raw_mellin h0 h1
  obtain ⟨hj, hw⟩ := i12HSF1_sub_integral h0 h1
  have hn : 1 - ε ≠ 0 := by
    intro e
    have H := congrArg Complex.re e
    simp at H
    linarith
  have he : ∀ z : ℝ, (z : ℂ) ^ (-ε - 1) *
      (i12HSUParam ε (i12HSWofZ z) + ((((z / (1 + z) : ℝ) : ℂ) ^ (1 - ε)) - 1) / (1 - ε)) =
        (z : ℂ) ^ (-ε - 1) * i12HSUParam ε (i12HSWofZ z) + i12HSF1Sub ε z / (1 - ε) := by
    intro z
    unfold i12HSF1Sub
    ring
  unfold i12HSF1Reg
  simp_rw [he]
  rw [integral_add hi (hj.div_const (1 - ε)), integral_div, hv, hw]
  field_simp [hn]

end QED.ThreeLoopD
