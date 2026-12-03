/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6UnitCoV
public import QED.Polylog.Basic
import QED.ThreeLoopD.SetDMastersI3FValXInt
import QED.Polylog.ExtraIntegrals

/-!
# The constant-period kernel on a unit square

Dilogarithm inversion cancels the dilogarithms at negative arguments.
The remaining arguments all belong to the unit interval.
-/

public section

open MeasureTheory Set Real QED.Polylog QED.ThreeLoopD QED.TwoLoop.UnitXClose
open scoped ENNReal

namespace QED.ThreeLoopE

private theorem i6_dilogI_one : dilogI 1 = π ^ 2 / 6 := by
  have he : (∫ x in (0 : ℝ)..1, dilogKer x) = ∫ x in (0 : ℝ)..1, log (1 - x) / x := by
    refine intervalIntegral.integral_congr_uIoo fun x hx => ?_
    rw [uIoo_of_le zero_le_one] at hx
    rw [dilogKer, ite_eq_right hx.1.ne']
  rw [dilogI, he, intervalIntegrable_and_integral_log_one_sub_div.2]
  ring

private theorem i6_dilog_ratio_pair_aux {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    dilogI (1 - 1 / x) + dilogI (1 - x) = -(log x ^ 2) / 2 := by
  have h := i3X_dilogI_landen (x := 1 - x) ⟨by linarith, by linarith⟩
  rw [sub_sub_cancel] at h
  have he : 1 - 1 / x = -((1 - x) / x) := by field_simp; ring
  rw [he, h]
  ring

private theorem i6_dilog_ratio_pair {x : ℝ} (hx : 0 < x) :
    dilogI (1 - 1 / x) + dilogI (1 - x) = -(log x ^ 2) / 2 := by
  rcases lt_trichotomy x 1 with h | rfl | h
  · exact i6_dilog_ratio_pair_aux hx h
  · simp
  · have hh := i6_dilog_ratio_pair_aux (one_div_pos.mpr hx) ((div_lt_one hx).2 h)
    simpa only [one_div, inv_inv, log_inv, neg_sq, add_comm] using hh

/-- The numerator of the unit-square integrand. -/
@[expose] noncomputable def i6ValueUnitNumerator (x u : ℝ) : ℝ :=
  let A := 1 - x * u
  let B := 1 - x * (2 - x) * u
  let v := B / (1 - u)
  let L := log B - 2 * log A
  let R := log (x ^ 2 * u / v)
  2 * (π ^ 2 / 6 + Li₂ (1 - x) - Li₂ (1 - x * u) - Li₂ (1 - x / v)) +
    L * R + (x / (1 - x)) * log u * log v

private theorem i6_aDilog_simplify {c n : ℝ} (hc : 0 < c) (hn : 0 < n) :
    let t := c + n
    let x := n / t
    let u := t / (t + 1)
    let v := (t + c ^ 2) / t
    i6ValueADilog c n =
      (2 * (π ^ 2 / 6 + Li₂ (1 - x) - Li₂ (1 - x * u) - Li₂ (1 - x / v)) +
        log (v * (t + 1) / (c + 1) ^ 2) * log (x ^ 2 * u / v) +
          (x / (1 - x)) * log u * log v) / (n * t) := by
  dsimp only
  let t := c + n
  let C := t + c ^ 2
  let x := n / t
  let u := t / (t + 1)
  let v := C / t
  let w := C / (t + 1)
  let r := C / n
  let s := n / (t + 1)
  let L := log (v * (t + 1) / (c + 1) ^ 2)
  have ht : 0 < t := by unfold t; positivity
  have hC : 0 < C := by unfold C; positivity
  have hx : 0 < x := by unfold x; positivity
  have hx1 : x < 1 := (div_lt_one ht).2 (by unfold t; linarith)
  have hu : 0 < u := by unfold u; positivity
  have hu1 : u < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hv : 0 < v := by unfold v; positivity
  have hv1 : 1 ≤ v := by
    apply (le_div_iff₀ ht).mpr
    unfold C
    linarith [sq_nonneg c]
  have hr : 0 < r := by unfold r; positivity
  have hs : 0 < s := by unfold s; positivity
  have hsxu : s = x * u := by unfold s x u; field_simp
  have hs1 : s < 1 := by
    rw [hsxu]
    exact (mul_lt_mul_of_pos_left hu1 hx).trans_le (by simpa using hx1.le)
  have hvx : 0 < x / v := by positivity
  have hvx1 : x / v < 1 := (div_lt_one hv).2 (hx1.trans_le hv1)
  have hus : u / s = 1 / x := by unfold u s x; field_simp
  have hws : w / s = r := by unfold w s r; field_simp
  have hwr : w / r = s := by unfold w r s; field_simp
  have hvr : v / r = x := by unfold v r x; field_simp
  have hrv : 1 / r = x / v := by unfold r x v; field_simp
  have hlogs : log s = log x + log u := by rw [hsxu, log_mul hx.ne' hu.ne']
  have hlogr : log r = log v - log x := by
    have hh : r = v / x := by unfold r v x; field_simp
    rw [hh, log_div hv.ne' hx.ne']
  have hcoef : t / c = 1 + x / (1 - x) := by
    have hxC : 1 - x = c / t := by unfold x t; field_simp; ring
    rw [hxC]
    unfold x t
    field_simp
  have hinv (z : ℝ) (hz : 0 < z) :
      dilogI (1 - 1 / z) = -(log z ^ 2) / 2 - dilogI (1 - z) := by
    linarith only [i6_dilog_ratio_pair hz]
  have hvsp : v / s = 1 / (s / v) := by field_simp
  have hflip : dilogI (1 - r) = -(log r ^ 2) / 2 - dilogI (1 - 1 / r) := by
    linarith only [i6_dilog_ratio_pair hr]
  have hR : log s - log r = log (x ^ 2 * u / v) := by
    rw [hlogs, hlogr, log_div (by positivity) hv.ne',
      log_mul (by positivity) hu.ne', log_pow]
    push_cast
    ring
  change ((π ^ 2 / 6 - dilogI (1 - s / v) +
    ((dilogI (1 - 1 / s) - dilogI (1 - u / s)) +
      (dilogI (1 - w / s) - dilogI (1 - v / s))) -
    t / c * (-log u * log v) + L * (log s - log r) +
    ((dilogI 1 - dilogI (1 - 1 / r)) + (dilogI (1 - v / r) - dilogI (1 - w / r)))) /
      (n * t)) = _
  rw [i6_dilogI_one, hus, hws, hwr, hvr, hvsp, hinv s hs, hinv x hx,
    hinv (s / v) (div_pos hs hv), hflip, hcoef, hR, hrv]
  rw [dilogI_eq_Li₂ (show 1 - x ∈ Ioo (-1 : ℝ) 1 from ⟨by linarith, by linarith⟩),
    dilogI_eq_Li₂ (show 1 - s ∈ Ioo (-1 : ℝ) 1 from ⟨by linarith, by linarith⟩),
    dilogI_eq_Li₂ (show 1 - x / v ∈ Ioo (-1 : ℝ) 1 from ⟨by linarith, by linarith⟩)]
  rw [log_div hs.ne' hv.ne', hlogs, hlogr]
  change _ = (2 * (π ^ 2 / 6 + Li₂ (1 - x) - Li₂ (1 - x * u) - Li₂ (1 - x / v)) +
    L * log (x ^ 2 * u / v) + (x / (1 - x)) * log u * log v) / (n * t)
  rw [← hsxu]
  ring

/-- The compact Jacobian leaves the explicit measures \(dx/x\) and \(du/(u(1-u))\). -/
theorem i6_unitKernel_density {x u : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    u / (1 - u) ^ 3 * i6ValueADilog (u / (1 - u) * (1 - x)) (u / (1 - u) * x) =
      i6ValueUnitNumerator x u / (x * (u * (1 - u))) := by
  have hx0 := hx.1
  have hu0 := hu.1
  have hx' := sub_pos.mpr hx.2
  have hu' := sub_pos.mpr hu.2
  let t := u / (1 - u)
  have ht : 0 < t := by unfold t; positivity
  have hsum : t * (1 - x) + t * x = t := by ring
  have hshare : t * x / t = x := by field_simp
  have hscale : t / (t + 1) = u := by unfold t; field_simp; ring
  have hv : (t + (t * (1 - x)) ^ 2) / t = (1 - x * (2 - x) * u) / (1 - u) := by
    unfold t
    field_simp
    ring
  have hA : 0 < 1 - x * u :=
    sub_pos.mpr ((mul_lt_mul_of_pos_left hu.2 hx0).trans_le (by simpa using hx.2.le))
  have hB : 0 < 1 - x * (2 - x) * u := by
    have hh := sq_nonneg (1 - x)
    have h1 : x * (2 - x) ≤ 1 := by nlinarith only [hh]
    have h2 := mul_le_mul_of_nonneg_right h1 hu0.le
    linarith [hu.2]
  have hL : log (((1 - x * (2 - x) * u) / (1 - u)) * (t + 1) / (t * (1 - x) + 1) ^ 2) =
      log (1 - x * (2 - x) * u) - 2 * log (1 - x * u) := by
    have he : ((1 - x * (2 - x) * u) / (1 - u)) * (t + 1) / (t * (1 - x) + 1) ^ 2 =
        (1 - x * (2 - x) * u) / (1 - x * u) ^ 2 := by
      unfold t
      field_simp
      ring
    rw [he, log_div hB.ne' (pow_ne_zero _ hA.ne'), log_pow]
    norm_num
  change _ * i6ValueADilog (t * (1 - x)) (t * x) = _
  rw [i6_aDilog_simplify (mul_pos ht hx') (mul_pos ht hx0)]
  simp only [hsum, hshare, hscale, hv, hL]
  unfold i6ValueUnitNumerator t
  field_simp

private theorem i6_measurable_dilogI : Measurable dilogI := by
  let A : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 ≤ p.1}
  let B : Set (ℝ × ℝ) := {p | p.1 < p.2 ∧ p.2 ≤ 0}
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  have hB : MeasurableSet B :=
    (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have hker : Measurable dilogKer := by
    unfold dilogKer
    exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
  have h₁ := ((hker.comp measurable_snd).indicator hA).stronglyMeasurable.integral_prod_right'
    (ν := volume)
  have h₂ := ((hker.comp measurable_snd).indicator hB).stronglyMeasurable.integral_prod_right'
    (ν := volume)
  have he (x : ℝ) :
      dilogI x = -((∫ y : ℝ, A.indicator (dilogKer ∘ Prod.snd) (x, y)) -
        (∫ y : ℝ, B.indicator (dilogKer ∘ Prod.snd) (x, y))) := by
    unfold dilogI intervalIntegral
    congr 2
    · rw [← integral_indicator measurableSet_Ioc]
      rfl
    · rw [← integral_indicator measurableSet_Ioc]
      rfl
  rw [show dilogI = fun x =>
    -((∫ y : ℝ, A.indicator (dilogKer ∘ Prod.snd) (x, y)) -
      (∫ y : ℝ, B.indicator (dilogKer ∘ Prod.snd) (x, y))) from funext he]
  exact (h₁.measurable.sub h₂.measurable).neg

/-- The constant coefficient in the compact scale/share chart. -/
theorem setEI6F_zero_eq_unit :
    setEI6F 0 = ((∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ x in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (i6ValueUnitNumerator x u / (x * (u * (1 - u))))).toReal : ℂ) := by
  let g (c n : ℝ) := ENNReal.ofReal (i6ValueADilog c n)
  have hg : Measurable (fun p : ℝ × ℝ => g p.1 p.2) := by
    unfold g i6ValueADilog
    dsimp only
    have hd := i6_measurable_dilogI
    fun_prop (disch := assumption)
  rw [setEI6F_zero_eq_aDilog]
  change ((∫⁻ n in Ioi (0 : ℝ), ∫⁻ c in Ioi (0 : ℝ), g c n).toReal : ℂ) = _
  rw [i6_pair_orthant_to_square g hg]
  congr 2
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have hu0 := hu.1
  have huv := sub_pos.mpr hu.2
  unfold g
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ u / (1 - u) ^ 3), i6_unitKernel_density hx hu]

end QED.ThreeLoopE
