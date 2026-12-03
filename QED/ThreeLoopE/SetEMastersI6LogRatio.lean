/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TwoLoop.UnitXCloseDilog
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import QED.Polylog.ExtraIntegrals
import QED.ThreeLoopD.SetDMastersI3FValE3

/-!
# Affine logarithm integrals for the dotted set (e) master

The reciprocal coordinate sends an affine logarithm ratio on the positive
half-line to a difference of two dilogarithm kernels on the unit interval.
-/

public section

open MeasureTheory Set Real Filter Topology QED.Polylog QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

private theorem i6_scaled_dilog {z : ℝ} (hz : z < 1) :
    IntervalIntegrable (fun x => log (1 - z * x) / x) volume 0 1 ∧
      (∫ x in (0 : ℝ)..1, log (1 - z * x) / x) = -dilogI z := by
  by_cases h0 : z = 0
  · subst z
    simp
  have hc : ContinuousOn (fun x : ℝ => z * dilogKer (z * x)) (uIcc 0 1) := by
    refine continuousOn_const.mul (continuousOn_dilogKer.comp (by fun_prop) ?_)
    rw [uIcc_of_le zero_le_one]
    intro x hx
    change z * x < 1
    by_cases hz0 : 0 ≤ z
    · exact (mul_le_of_le_one_right hz0 hx.2).trans_lt hz
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hz0) hx.1).trans_lt one_pos
  have he (x : ℝ) (hx : x ∈ uIoo 0 1) :
      z * dilogKer (z * x) = log (1 - z * x) / x := by
    rw [uIoo_of_le zero_le_one] at hx
    rw [dilogKer, ite_eq_right (mul_ne_zero h0 hx.1.ne')]
    field_simp
  refine ⟨hc.intervalIntegrable.congr_uIoo he, ?_⟩
  rw [← intervalIntegral.integral_congr_uIoo he, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left dilogKer h0]
  simp [dilogI, smul_eq_mul, h0]

private theorem i6_scaled_dilog_le {z : ℝ} (hz : z ≤ 1) :
    IntervalIntegrable (fun x => log (1 - z * x) / x) volume 0 1 ∧
      (∫ x in (0 : ℝ)..1, log (1 - z * x) / x) = -dilogI z := by
  rcases hz.eq_or_lt with rfl | hz
  · simp only [one_mul, dilogI, neg_neg]
    refine ⟨intervalIntegrable_and_integral_log_one_sub_div.1, ?_⟩
    apply intervalIntegral.integral_congr_uIoo
    intro x hx
    rw [uIoo_of_le zero_le_one] at hx
    rw [dilogKer, ite_eq_right hx.1.ne']
  · exact i6_scaled_dilog hz

private theorem i6_reciprocal_image {s : ℝ} (hs : 0 < s) :
    (fun x => s * (1 - x) / x) '' Ioo 0 1 = Ioi 0 := by
  ext a
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact div_pos (mul_pos hs (sub_pos.mpr hx.2)) hx.1
  · intro ha
    have ha0 : 0 < a := ha
    refine ⟨s / (s + a), ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩, ?_⟩
    dsimp only
    field_simp
    ring

private theorem i6_reciprocal_inj {s : ℝ} (hs : 0 < s) :
    InjOn (fun x => s * (1 - x) / x) (Ioo 0 1) := by
  intro x hx y hy he
  have he' := (div_eq_div_iff hx.1.ne' hy.1.ne').mp he
  have he'' : s * x = s * y := by linear_combination -he'
  exact mul_left_cancel₀ hs.ne' he''

private theorem i6_reciprocal_deriv {s x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun x => s * (1 - x) / x) (-s / x ^ 2) x := by
  refine ((((hasDerivAt_id' x).const_sub 1).const_mul s).div
    (hasDerivAt_id' x) hx).congr_deriv ?_
  ring

private theorem i6_log_ratio_density {r t s x : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hs : 0 < s)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    let a := s * (1 - x) / x
    |(-s / x ^ 2)| * ((log (a + r) - log (a + t)) / (a + s)) =
      log (1 - (1 - r / s) * x) / x - log (1 - (1 - t / s) * x) / x := by
  have hx0 := hx.1
  have hX : 0 < 1 - x := sub_pos.mpr hx.2
  have phr (p : ℝ) (hp : 0 ≤ p) : 0 < 1 - (1 - p / s) * x := by
    have hn : 0 ≤ p / s * x := by positivity
    linarith only [hX, hn, show (1 - p / s) * x = x - p / s * x by ring]
  have hform (p : ℝ) : s * (1 - x) / x + p = (s / x) * (1 - (1 - p / s) * x) := by
    field_simp
    ring
  have hscale : s * (1 - x) / x + s = s / x := by field_simp; ring
  dsimp only
  rw [hscale, hform r, hform t, log_mul (by positivity) (phr r hr).ne',
    log_mul (by positivity) (phr t ht).ne', neg_div, abs_neg, abs_of_pos (by positivity)]
  field_simp
  ring

/-- Integrability and the value of an affine logarithm ratio on the positive half-line. -/
theorem i6_log_ratio_integral {r t s : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hs : 0 < s) :
    IntegrableOn (fun a => (log (a + r) - log (a + t)) / (a + s)) (Ioi 0) ∧
      (∫ a in Ioi 0, (log (a + r) - log (a + t)) / (a + s)) =
        dilogI (1 - t / s) - dilogI (1 - r / s) := by
  let f (a : ℝ) := (log (a + r) - log (a + t)) / (a + s)
  let T (x : ℝ) := s * (1 - x) / x
  let td (x : ℝ) := -s / x ^ 2
  let g (x : ℝ) := log (1 - (1 - r / s) * x) / x - log (1 - (1 - t / s) * x) / x
  have hT : T '' Ioo 0 1 = Ioi 0 := i6_reciprocal_image hs
  have hInj : InjOn T (Ioo 0 1) := i6_reciprocal_inj hs
  have hd (x : ℝ) (hx : x ∈ Ioo 0 1) : HasDerivWithinAt T (td x) (Ioo 0 1) x :=
    (i6_reciprocal_deriv hx.1.ne').hasDerivWithinAt
  have he (x : ℝ) (hx : x ∈ Ioo 0 1) : |td x| • f (T x) = g x :=
    i6_log_ratio_density hr ht hs hx
  obtain ⟨hri, hrv⟩ := i6_scaled_dilog_le (sub_le_self 1 (div_nonneg hr hs.le))
  obtain ⟨hti, htv⟩ := i6_scaled_dilog_le (sub_le_self 1 (div_nonneg ht hs.le))
  constructor
  · change IntegrableOn f (Ioi 0)
    rw [← hT, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hInj]
    exact (integrableOn_congr_fun he measurableSet_Ioo).mpr
      ((hri.sub hti).1.mono_set Ioo_subset_Ioc_self)
  · change (∫ a in Ioi 0, f a) = _
    rw [← hT, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hInj,
      setIntegral_congr_fun measurableSet_Ioo he, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    dsimp only [g]
    rw [intervalIntegral.integral_sub hri hti, hrv, htv]
    ring

/-- The balanced combination of logarithms in the massive parameter. -/
@[expose] noncomputable def i6BalancedLog (u v a : ℝ) : ℝ :=
  log (1 + a / u) + log (1 + a / v) - log (1 + a) - log (1 + a / (u * v))

private noncomputable def i6BalancedPrim (u v a : ℝ) : ℝ :=
  -dilogI (-(a / u)) + -dilogI (-(a / v)) - (-dilogI (-a)) - (-dilogI (-(a / (u * v))))

private theorem i6_hasDerivAt_neg_dilog {u a : ℝ} (hu : 0 < u) (ha : 0 ≤ a) :
    HasDerivAt (fun x => -dilogI (-(x / u)))
      (if a = 0 then u⁻¹ else log (1 + a / u) / a) a := by
  have hd := ((hasDerivAt_id' a).div_const u).neg
  have hlt : -(a / u) < 1 := (neg_nonpos.mpr (div_nonneg ha hu.le)).trans_lt one_pos
  by_cases h : a = 0
  · subst a
    refine ((hasDerivAt_dilogI hlt).comp 0 hd).neg.congr_deriv ?_
    simp [dilogKer, one_div]
  · have hne : -(a / u) ≠ 0 := neg_ne_zero.mpr (div_ne_zero h hu.ne')
    refine ((hasDerivAt_dilogI_of_ne hlt hne).comp a hd).neg.congr_deriv ?_
    simp only [ite_eq_right h, sub_neg_eq_add, one_div]
    field_simp [hu.ne', h]

private theorem i6_balanced_limit {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Tendsto (i6BalancedPrim u v) atTop (𝓝 (-log u * log v)) := by
  have hsmall (b : ℝ) (hb : 0 < b) :
      Tendsto (fun a : ℝ => dilogI (-(1 / (a / b)))) atTop (𝓝 0) :=
    QED.ThreeLoopD.i3E_tendsto_dilogI (by
      have h := (tendsto_inv_atTop_zero.comp (tendsto_id.atTop_div_const hb)).neg
      simpa only [one_div, Function.comp_apply, id_eq, neg_zero] using h)
  have hh := (((hsmall u hu).add (hsmall v hv)).sub
    (hsmall 1 one_pos)).sub (hsmall (u * v) (mul_pos hu hv))
  have hsum := hh.const_add (-log u * log v)
  simp only [add_zero, sub_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  unfold i6BalancedPrim
  have hm : -dilogI (-a) = π ^ 2 / 6 + log a ^ 2 / 2 + dilogI (-(1 / a)) :=
    QED.ThreeLoopD.i3E_neg_dilogI_neg ha
  rw [QED.ThreeLoopD.i3E_neg_dilogI_neg (div_pos ha hu),
    QED.ThreeLoopD.i3E_neg_dilogI_neg (div_pos ha hv),
    hm,
    QED.ThreeLoopD.i3E_neg_dilogI_neg (div_pos ha (mul_pos hu hv))]
  simp only [div_one]
  rw [log_div ha.ne' hu.ne', log_div ha.ne' hv.ne',
    log_div ha.ne' (mul_pos hu hv).ne', log_mul hu.ne' hv.ne']
  ring

/-- The balanced logarithms have an absolutely convergent integral. -/
theorem i6_balanced_log_integral {u v : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (hv1 : 1 ≤ v) :
    IntegrableOn (fun a => i6BalancedLog u v a / a) (Ioi 0) ∧
      (∫ a in Ioi 0, i6BalancedLog u v a / a) = -log u * log v := by
  have hv : 0 < v := zero_lt_one.trans_le hv1
  let f (a : ℝ) := if a = 0 then u⁻¹ + v⁻¹ - 1 - (u * v)⁻¹ else i6BalancedLog u v a / a
  have hd (a : ℝ) (ha : a ∈ Ici (0 : ℝ)) : HasDerivAt (i6BalancedPrim u v) (f a) a := by
    have h := (((i6_hasDerivAt_neg_dilog hu ha).add (i6_hasDerivAt_neg_dilog hv ha)).sub
      (i6_hasDerivAt_neg_dilog one_pos ha)).sub (i6_hasDerivAt_neg_dilog (mul_pos hu hv) ha)
    suffices heq : (((if a = 0 then u⁻¹ else log (1 + a / u) / a) +
        (if a = 0 then v⁻¹ else log (1 + a / v) / a)) -
        (if a = 0 then 1⁻¹ else log (1 + a / 1) / a)) -
        (if a = 0 then (u * v)⁻¹ else log (1 + a / (u * v)) / a) = f a by
      exact (h.congr_deriv heq).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by
          simp only [i6BalancedPrim, Pi.add_apply, Pi.sub_apply, div_one])
    by_cases h0 : a = 0
    · simp [f, h0]
    · simp only [f, i6BalancedLog, ite_eq_right h0, div_one]
      ring
  have he (a : ℝ) (ha : a ∈ Ioi (0 : ℝ)) : f a = i6BalancedLog u v a / a :=
    ite_eq_right (mem_Ioi.mp ha).ne'
  have hpos (a : ℝ) (ha : a ∈ Ioi (0 : ℝ)) : 0 ≤ f a := by
    have ha0 : 0 < a := ha
    rw [he a ha]
    apply div_nonneg _ ha0.le
    unfold i6BalancedLog
    rw [sub_sub, ← log_mul (by positivity) (by positivity),
      ← log_mul (by positivity) (by positivity), sub_nonneg]
    apply log_le_log (by positivity)
    apply sub_nonneg.mp
    have hh : 0 ≤ a / (u * v) * (1 - u) * (v - 1) := by positivity
    convert hh using 1
    field_simp
    ring
  have hl := i6_balanced_limit hu hv
  have hzero : i6BalancedPrim u v 0 = 0 := by simp [i6BalancedPrim]
  constructor
  · exact (integrableOn_congr_fun he measurableSet_Ioi).mp
      (integrableOn_Ioi_deriv_of_nonneg' hd hpos hl)
  · rw [← setIntegral_congr_fun measurableSet_Ioi he,
      integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos hl, hzero, sub_zero]

/-- A logarithm integrated against a difference of two reciprocal affine factors. -/
theorem i6_log_reciprocal_diff_integral {s v : ℝ} (hs : 0 < s) (hv : 0 < v) :
    IntegrableOn (fun a => (1 / a - 1 / (a + s)) * log (1 + a / v)) (Ioi 0) ∧
      (∫ a in Ioi 0, (1 / a - 1 / (a + s)) * log (1 + a / v)) =
        π ^ 2 / 6 - dilogI (1 - s / v) := by
  let f (a : ℝ) := (1 / a - 1 / (a + s)) * log (1 + a / v)
  let T (x : ℝ) := s * (1 - x) / x
  let td (x : ℝ) := -s / x ^ 2
  let g (y : ℝ) := log (1 - (1 - s / v) * y) / y - log (1 - y) / y
  have hT : T '' Ioo 0 1 = Ioi 0 := i6_reciprocal_image hs
  have hi : InjOn T (Ioo 0 1) := i6_reciprocal_inj hs
  have hd (x : ℝ) (hx : x ∈ Ioo 0 1) : HasDerivWithinAt T (td x) (Ioo 0 1) x :=
    (i6_reciprocal_deriv hx.1.ne').hasDerivWithinAt
  have he (x : ℝ) (hx : x ∈ Ioo 0 1) : |td x| • f (T x) = g (1 - x) := by
    have hx0 := hx.1
    have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
    have hpos : 0 < x + s / v * (1 - x) := by positivity
    have hN : 1 - (1 - s / v) * (1 - x) = x + s / v * (1 - x) := by ring
    have hL : 1 + T x / v = (x + s / v * (1 - x)) / x := by unfold T; field_simp
    have hprec : |td x| * (1 / T x - 1 / (T x + s)) = (1 - x)⁻¹ := by
      unfold T td
      rw [neg_div, abs_neg, abs_of_pos (by positivity)]
      have hh : s * (1 - x) / x + s = s / x := by field_simp; ring
      rw [hh]
      field_simp
      ring
    simp only [smul_eq_mul, f, ← mul_assoc, hprec, hL, g, sub_sub_cancel, hN]
    rw [log_div hpos.ne' hx0.ne']
    ring
  obtain ⟨hzi, hzv⟩ := i6_scaled_dilog (show 1 - s / v < 1 by linarith [div_pos hs hv])
  obtain ⟨hoi, hov⟩ := intervalIntegrable_and_integral_log_one_sub_div
  have hgi : IntervalIntegrable g volume 0 1 := hzi.sub hoi
  have hgr : IntervalIntegrable (fun x => g (1 - x)) volume 0 1 := by
    simpa only [sub_zero, sub_self] using (hgi.comp_sub_left 1).symm
  constructor
  · rw [show (fun a => (1 / a - 1 / (a + s)) * log (1 + a / v)) = f from rfl, ← hT,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hi]
    exact (integrableOn_congr_fun he measurableSet_Ioo).mpr (hgr.1.mono_set Ioo_subset_Ioc_self)
  · change (∫ a in Ioi 0, f a) = _
    rw [← hT, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hi,
      setIntegral_congr_fun measurableSet_Ioo he, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_sub_left g 1, sub_self, sub_zero]
    dsimp only [g]
    rw [intervalIntegral.integral_sub hzi hoi, hzv, hov]
    ring

/-- A difference of reciprocal affine functions has an integrable logarithmic primitive. -/
theorem i6_reciprocal_diff_integral {r s : ℝ} (hs : 0 < s) (hrs : s ≤ r) :
    IntegrableOn (fun a => 1 / (a + r) - 1 / (a + s)) (Ioi 0) ∧
      (∫ a in Ioi 0, (1 / (a + r) - 1 / (a + s))) = log s - log r := by
  have hr := hs.trans_le hrs
  let G (a : ℝ) := log (a + r) - log (a + s)
  have he (a : ℝ) (ha : a ∈ Ici (0 : ℝ)) :
      HasDerivAt G (1 / (a + r) - 1 / (a + s)) a := by
    have ha0 : 0 ≤ a := ha
    exact (((hasDerivAt_id' a).add_const r).log (by positivity)).sub
      (((hasDerivAt_id' a).add_const s).log (by positivity))
  have hnon (a : ℝ) (ha : a ∈ Ioi (0 : ℝ)) : 1 / (a + r) - 1 / (a + s) ≤ 0 := by
    have ha0 : 0 < a := ha
    exact sub_nonpos.mpr (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have hl : Tendsto G atTop (𝓝 0) := by
    simpa only [sub_neg_eq_add, G] using
      (QED.ThreeLoopD.i3E_tendsto_log_sub (p := -r) (q := s))
  refine ⟨integrableOn_Ioi_deriv_of_nonpos' he hnon hl, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonpos' he hnon hl]
  simp [G]

end QED.ThreeLoopE
