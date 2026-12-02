/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadQregJet
import QED.ThreeLoopD.SetDMastersI12RHighPt
import Mathlib.Analysis.Calculus.DSlope

/-!
# Set (d), master I₁₂: analytic extension of the regular fixed-scale face

The normalized scale moment is the divided difference of an
exponential. A power integral gives its decay on the ratio half-line,
including at zero regulator.
-/

public section

open Set Filter MeasureTheory Complex Metric
open scoped Topology

namespace QED.ThreeLoopD

/-- Entire extension of the fixed-scale moment with the factor (1-ε) removed. -/
@[expose] noncomputable def i12HSBadFaceMomentEntire (ε : ℂ) (r : ℝ) : ℂ :=
  let y := i12H 0 * r
  dslope (fun e : ℂ => exp ((Real.log (1 + y) : ℂ) * e)) 0 ε / (y : ℂ)

theorem i12HSBadFaceMomentEntire_eq_integral (ε : ℂ) {r : ℝ} (hr : 0 < r) :
    i12HSBadFaceMomentEntire ε r =
      (∫ t in (1 : ℝ)..(1 + i12H 0 * r), (t : ℂ) ^ (ε - 1)) / ((i12H 0 * r : ℝ) : ℂ) := by
  let y := i12H 0 * r
  have hH : 0 < i12H 0 := by norm_num [i12H]
  have hy : 0 < y := mul_pos hH hr
  have hv : 0 < 1 + y := by positivity
  change dslope (fun e : ℂ => exp ((Real.log (1 + y) : ℂ) * e)) 0 ε / (y : ℂ) =
    (∫ t in (1 : ℝ)..(1 + y), (t : ℂ) ^ (ε - 1)) / (y : ℂ)
  congr 1
  rcases eq_or_ne ε 0 with rfl | hε
  · rw [dslope_same]
    have hd := ((hasDerivAt_id (0 : ℂ)).const_mul (Real.log (1 + y) : ℂ)).cexp
    have hD : deriv (fun e : ℂ => exp ((Real.log (1 + y) : ℂ) * e)) 0 =
        (Real.log (1 + y) : ℂ) := by simpa using hd.deriv
    rw [hD, ← div_one (1 + y), ← integral_inv_of_pos zero_lt_one (by linarith : 0 < 1 + y)]
    rw [div_one, ← intervalIntegral.integral_ofReal]
    congr 1
    funext t
    simp only [zero_sub, cpow_neg, cpow_one, ofReal_inv]
  · have hε' : ε - 1 ≠ -1 := fun h => hε (by linear_combination h)
    have h0 : (0 : ℝ) ∉ uIcc (1 : ℝ) (1 + y) := by
      rw [uIcc_of_le (by linarith : 1 ≤ 1 + y)]
      intro h
      linarith [h.1]
    rw [dslope_of_ne _ hε, slope_def_field, sub_zero, mul_zero, exp_zero,
      integral_cpow (Or.inr ⟨hε', h0⟩), sub_add_cancel, ofReal_one, one_cpow,
      i12_cpow_lin hv]

theorem i12HSBadFaceMomentEntire_analytic (r : ℝ) (ε : ℂ) :
    AnalyticAt ℂ (fun e => i12HSBadFaceMomentEntire e r) ε := by
  let f : ℂ → ℂ := fun e => exp ((Real.log (1 + i12H 0 * r) : ℂ) * e)
  change AnalyticAt ℂ (fun e => dslope f 0 e / ((i12H 0 * r : ℝ) : ℂ)) ε
  have ha : AnalyticAt ℂ (dslope f 0) ε := by
    rcases eq_or_ne ε 0 with rfl | hε
    · have h : AnalyticAt ℂ f 0 := by unfold f; fun_prop
      obtain ⟨p, hp⟩ := h
      exact ⟨_, hp.has_fpower_series_dslope_fslope⟩
    · have h : AnalyticAt ℂ (fun e => (f e - f 0) / e) ε := by
        unfold f
        exact AnalyticAt.div (by fun_prop) analyticAt_id hε
      apply h.congr
      filter_upwards [isOpen_ne.mem_nhds hε] with z hz
      simp only [dslope_of_ne _ hz, slope_def_field, sub_zero]
  exact ha.div_const

private theorem i12HSBadFaceMomentEntire_bound {ε : ℂ} (hε : ‖ε‖ < 1 / 100)
    {r : ℝ} (hr : 0 < r) :
    ‖i12HSBadFaceMomentEntire ε r‖ ≤ 1 ∧
      (1 ≤ r → ‖i12HSBadFaceMomentEntire ε r‖ ≤ 32 * r ^ (-(7 / 8) : ℝ)) := by
  have hH : i12H 0 = 1 / 2 := by norm_num [i12H]
  let y := i12H 0 * r
  have hy : 0 < y := mul_pos (by rw [hH]; norm_num) hr
  have hV : 1 ≤ 1 + y := by linarith
  have hE : (ε - 1).re ≤ -(7 / 8) := by
    simp only [sub_re, one_re]
    linarith [re_le_norm ε]
  rw [i12HSBadFaceMomentEntire_eq_integral ε hr]
  change ‖(∫ t in (1 : ℝ)..(1 + y), (t : ℂ) ^ (ε - 1)) / (y : ℂ)‖ ≤ 1 ∧
    (1 ≤ r →
      ‖(∫ t in (1 : ℝ)..(1 + y), (t : ℂ) ^ (ε - 1)) / (y : ℂ)‖ ≤ 32 * r ^ (-(7 / 8) : ℝ))
  rw [norm_div, norm_real, Real.norm_of_nonneg hy.le]
  constructor
  · rw [div_le_one hy]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 1) (b := 1 + y) (C := 1) (f := fun t : ℝ => (t : ℂ) ^ (ε - 1)) (by
        intro t ht
        rw [uIoc_of_le hV] at ht
        have ht' := zero_lt_one.trans ht.1
        rw [norm_cpow_eq_rpow_re_of_pos ht']
        exact Real.rpow_le_one_of_one_le_of_nonpos ht.1.le (hE.trans (by norm_num)))
    simpa only [add_sub_cancel_left, abs_of_nonneg hy.le, one_mul] using h
  · intro hr₁
    have hi : IntervalIntegrable (fun t : ℝ => t ^ (-(7 / 8) : ℝ)) volume 1 (1 + y) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hI : ‖∫ t in (1 : ℝ)..(1 + y), (t : ℂ) ^ (ε - 1)‖ ≤
        ∫ t in (1 : ℝ)..(1 + y), t ^ (-(7 / 8) : ℝ) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hV ?_ hi
      refine Eventually.of_forall fun t ht => ?_
      have ht' := zero_lt_one.trans ht.1
      rw [norm_cpow_eq_rpow_re_of_pos ht']
      exact Real.rpow_le_rpow_of_exponent_le ht.1.le hE
    rw [integral_rpow (Or.inl (by norm_num)), Real.one_rpow] at hI
    norm_num at hI
    have hY : 1 + y ≤ 2 * r := by dsimp [y]; rw [hH]; linarith
    have hb : (1 + y) ^ (1 / 8 : ℝ) ≤ 2 * r ^ (1 / 8 : ℝ) := by
      refine (Real.rpow_le_rpow (by positivity) hY (by norm_num)).trans ?_
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (1 / 8 : ℝ) ≤ 1)
      rw [Real.rpow_one] at h
      exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hr.le _)
    calc
      _ ≤ (16 * r ^ (1 / 8 : ℝ)) / y := (div_le_div_iff_of_pos_right hy).2 (by linarith)
      _ = _ := by
        dsimp [y]
        rw [hH, show r ^ (-(7 / 8) : ℝ) = r ^ (1 / 8 : ℝ) / r by
          rw [← Real.rpow_sub_one hr.ne']; congr 1; norm_num]
        ring

/-- The absolutely convergent integrand for the analytic numerator of the regular face. -/
@[expose] noncomputable def i12HSBadFaceNumKernel (ε : ℂ) (r : ℝ) : ℂ :=
  (r : ℂ) ^ ε * i12HSBadPhiSub ε r * i12HSBadFaceMomentEntire ε r

/-- The analytic numerator of the fixed-scale face. -/
@[expose] noncomputable def i12HSBadFaceNum (ε : ℂ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), i12HSBadFaceNumKernel ε r

@[expose] noncomputable def i12HSBadFaceNumBound (r : ℝ) : ℝ :=
  864 * (if r ≤ 1 then r ^ (-(1 / 2) : ℝ) else r ^ (-(17 / 16) : ℝ))

theorem norm_i12HSBadFaceNumKernel_le {ε : ℂ} (hε : ‖ε‖ < 1 / 100)
    {r : ℝ} (hr : 0 < r) : ‖i12HSBadFaceNumKernel ε r‖ ≤ i12HSBadFaceNumBound r := by
  obtain ⟨hb, hb'⟩ := i12HSBadFaceMomentEntire_bound hε hr
  have he := abs_le.mp ((abs_re_le_norm ε).trans hε.le)
  unfold i12HSBadFaceNumKernel i12HSBadFaceNumBound
  rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hr]
  have h := mul_le_mul_of_nonneg_left (norm_i12HSBadPhiSub_le hε hr)
    (Real.rpow_nonneg hr.le ε.re)
  by_cases hs : r ≤ 1
  · rw [ite_eq_left hs]
    calc
      _ ≤ (r ^ ε.re * (27 * r ^ (-(1 / 4) : ℝ))) * 1 :=
        mul_le_mul h hb (norm_nonneg _) (by
          exact mul_nonneg (Real.rpow_nonneg hr.le _) (by positivity))
      _ = 27 * r ^ (ε.re - 1 / 4) := by
        rw [mul_one, mul_left_comm, ← Real.rpow_add hr, sub_eq_add_neg]
      _ ≤ 864 * r ^ (-(1 / 2) : ℝ) :=
        mul_le_mul (by norm_num) (Real.rpow_le_rpow_of_exponent_ge hr hs (by linarith [he.1]))
          (Real.rpow_nonneg hr.le _) (by norm_num)
  · rw [ite_eq_right hs]
    calc
      _ ≤ (r ^ ε.re * (27 * r ^ (-(1 / 4) : ℝ))) * (32 * r ^ (-(7 / 8) : ℝ)) :=
        mul_le_mul h (hb' (le_of_not_ge hs)) (norm_nonneg _) (by
          exact mul_nonneg (Real.rpow_nonneg hr.le _) (by positivity))
      _ = 864 * r ^ (ε.re - 9 / 8) := by
        calc
          _ = 864 * ((r ^ ε.re * r ^ (-(1 / 4) : ℝ)) * r ^ (-(7 / 8) : ℝ)) := by ring
          _ = _ := by
            rw [← Real.rpow_add hr, ← Real.rpow_add hr]
            congr 2
            ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hs) (by linarith [he.2])) (by norm_num)

theorem integrableOn_i12HSBadFaceNumBound :
    IntegrableOn i12HSBadFaceNumBound (Ioi 0) := by
  have h1 : IntervalIntegrable (fun r : ℝ => r ^ (-(1 / 2) : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h2 : IntegrableOn (fun r : ℝ => r ^ (-(17 / 16) : ℝ)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hh : IntegrableOn _ (Ioc (0 : ℝ) 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 h1).const_mul (864 : ℝ)
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
  refine (hh.congr_fun ?_ measurableSet_Ioc).union
    (IntegrableOn.congr_fun (h2.const_mul (864 : ℝ)) ?_ measurableSet_Ioi)
  · intro r hr
    dsimp only [i12HSBadFaceNumBound]
    rw [ite_eq_left hr.2]
  · intro r hr
    dsimp only [i12HSBadFaceNumBound]
    rw [ite_eq_right (mem_Ioi.mp hr).not_ge]

theorem measurable_i12HSBadFaceNumKernel (ε : ℂ) :
    Measurable (i12HSBadFaceNumKernel ε) := by
  have hW : Measurable (i12HSBadFaceMomentEntire ε) := by
    rcases eq_or_ne ε 0 with rfl | hε
    · have h (r : ℝ) : i12HSBadFaceMomentEntire 0 r =
          (Real.log (1 + i12H 0 * r) : ℂ) / ((i12H 0 * r : ℝ) : ℂ) := by
        dsimp only [i12HSBadFaceMomentEntire]
        rw [dslope_same]
        have hd := ((hasDerivAt_id (0 : ℂ)).const_mul
          (Real.log (1 + i12H 0 * r) : ℂ)).cexp
        simp only [id_eq, mul_zero, exp_zero, one_mul, mul_one] at hd
        rw [hd.deriv]
      rw [funext h]
      fun_prop
    · unfold i12HSBadFaceMomentEntire
      simp only [dslope_of_ne _ hε, slope_def_field, sub_zero, mul_zero, exp_zero]
      fun_prop
  unfold i12HSBadFaceNumKernel
  exact Measurable.mul (by unfold i12HSBadPhiSub i12Phi0; fun_prop) hW

/-- Analyticity and Taylor derivatives of the numerator of the regular fixed-scale face. -/
theorem i12HSBadFaceNum_analytic_and_jet :
    AnalyticAt ℂ i12HSBadFaceNum 0 ∧
      ∀ n : ℕ, iteratedDeriv n i12HSBadFaceNum 0 =
        ∫ r in Ioi (0 : ℝ), iteratedDeriv n (fun ε => i12HSBadFaceNumKernel ε r) 0 := by
  refine i12HSBad_analytic_integral_and_derivs (F := i12HSBadFaceNumKernel) (R := 1 / 100)
    (by norm_num) ?_ (fun e => (measurable_i12HSBadFaceNumKernel e).aestronglyMeasurable)
    ?_ integrableOn_i12HSBadFaceNumBound
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun r hr e => ?_
    have ha := i12HSBad_analytic_cpow_exponent (mem_Ioi.mp hr) (e := e) analyticAt_id
    have hb := analyticAt_i12HSBadPhiSub (mem_Ioi.mp hr) e
    have hc := i12HSBadFaceMomentEntire_analytic r e
    unfold i12HSBadFaceNumKernel
    fun_prop
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun r hr _ hε =>
      norm_i12HSBadFaceNumKernel_le hε (mem_Ioi.mp hr)

/-- Analytic extension of the remaining fixed-scale face at zero regulator. -/
@[expose] noncomputable def i12HSBadFaceHol (ε : ℂ) : ℂ :=
  i12HSBadFaceNum ε / (1 - ε)

theorem analyticAt_i12HSBadFaceHol : AnalyticAt ℂ i12HSBadFaceHol 0 := by
  unfold i12HSBadFaceHol
  exact i12HSBadFaceNum_analytic_and_jet.1.div (by fun_prop) (by norm_num)

theorem i12HSBadFaceRegular_eq_hol {ε : ℂ} (hε : ε ≠ 0) :
    i12HSBadFaceRegular ε = i12HSBadFaceHol ε := by
  unfold i12HSBadFaceRegular i12HSBadFaceHol i12HSBadFaceNum
  rw [← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hH : 0 < i12H 0 := by norm_num [i12H]
  have hy : 0 < i12H 0 * r := mul_pos hH (mem_Ioi.mp hr)
  have hp : 0 < 1 + i12H 0 * r := by positivity
  have he : i12HSFaceTailMoment ε r = i12HSBadFaceMomentEntire ε r / (1 - ε) := by
    rw [i12HSFaceTailMoment_eq_pow_sub ε (mem_Ioi.mp hr)]
    unfold i12HSBadFaceMomentEntire
    simp only [dslope_of_ne _ hε, slope_def_field, sub_zero, mul_zero, exp_zero,
      i12_cpow_lin hp, div_div]
    congr 1
    ring
  rw [he, i12HSBadFaceNumKernel, mul_div_assoc]

end QED.ThreeLoopD
