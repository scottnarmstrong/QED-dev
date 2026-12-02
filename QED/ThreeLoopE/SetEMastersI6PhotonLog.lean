/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6Photon
import QED.Polylog.Deriv
import QED.Polylog.ExtraIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Logarithmic photon moment of the dotted set (e) master

The extra logarithm in the photon parameter has a dilogarithmic primitive
with argument in the unit interval.
-/

public section

open MeasureTheory Set Real Filter Topology QED.Polylog

namespace QED.ThreeLoopE

private noncomputable def i6PhotonLogPrim (k x : ℝ) : ℝ :=
  (Li₂ (k * x / (1 + k * x)) + log (1 + k * x) ^ 2 / 2 -
    log x * log (1 + k * x)) / k

private theorem i6_photonLogPrim_hasDerivAt {k x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    HasDerivAt (i6PhotonLogPrim k) (-log x / (1 + k * x)) x := by
  have hp : 0 < 1 + k * x := by positivity
  have hb : 0 < k * x / (1 + k * x) := by positivity
  have hb1 : k * x / (1 + k * x) < 1 := (div_lt_one hp).2 (by linarith)
  have he : 1 - k * x / (1 + k * x) = (1 + k * x)⁻¹ := by
    field_simp
    ring
  have hd := (hasDerivAt_id' x).const_mul k
  have h1 := hd.const_add 1
  have hlog := h1.log hp.ne'
  have hLi := (hasDerivAt_Li₂' ⟨hb, hb1⟩).comp x (hd.div h1 hp.ne')
  have h := ((hLi.add ((hlog.pow 2).div_const 2)).sub
    ((Real.hasDerivAt_log hx.ne').mul hlog)).div_const k
  refine h.congr_deriv ?_
  simp only [mul_one, he, Real.log_inv, neg_neg]
  field_simp
  ring

private theorem i6_photonLogPrim_tendsto_zero (k : ℝ) :
    Tendsto (i6PhotonLogPrim k) (𝓝[>] 0) (𝓝 0) := by
  have hA := ((hasDerivAt_id' (0 : ℝ)).const_mul k).const_add 1
  have hpos : (1 : ℝ) + k * 0 ≠ 0 := by simp
  have hlog := hA.log hpos
  have hL : Tendsto (fun x : ℝ => log (1 + k * x) / x) (𝓝[>] 0) (𝓝 k) := by
    have hd : HasDerivAt (fun x : ℝ => log (1 + k * x)) k 0 := by simpa using hlog
    refine hd.tendsto_slope_zero_right.congr fun x => ?_
    simp only [zero_add, mul_zero, add_zero, log_one, sub_zero, smul_eq_mul, div_eq_mul_inv]
    ring
  have hlog0 : Tendsto (fun x : ℝ => log (1 + k * x)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, add_zero, log_one] using
      hlog.continuousAt.continuousWithinAt.tendsto
  have hmul : Tendsto (fun x : ℝ => log x * log (1 + k * x)) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_mul_log_zero.mul hL
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    field_simp [hx.ne']
  have hb := (((hasDerivAt_id' (0 : ℝ)).const_mul k).div hA hpos).continuousAt
  have hLi : Tendsto (fun x : ℝ => Li₂ (k * x / (1 + k * x))) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ => k * x / (1 + k * x)) 0 := hb
    have h := (hc.continuousWithinAt (s := Ioi 0)).tendsto
    simp only [mul_zero, zero_div] at h
    simpa only [Function.comp_def, Li₂_zero] using hasDerivAt_Li₂_zero.continuousAt.tendsto.comp h
  change Tendsto (fun x =>
    (Li₂ (k * x / (1 + k * x)) + log (1 + k * x) ^ 2 / 2 -
      log x * log (1 + k * x)) / k) (𝓝[>] 0) (𝓝 0)
  simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, add_zero, sub_zero]
    using (((hLi.add ((hlog0.pow 2).div_const 2)).sub hmul).div_const k)

private theorem i6_photonLogPrim_tendsto_one {k : ℝ} (hk : 0 < k) :
    Tendsto (i6PhotonLogPrim k) (𝓝[<] 1)
      (𝓝 ((Li₂ (k / (1 + k)) + log (1 + k) ^ 2 / 2) / k)) := by
  have hd := i6_photonLogPrim_hasDerivAt hk (by norm_num : (0 : ℝ) < 1)
  simpa only [i6PhotonLogPrim, mul_one, log_one, zero_mul, sub_zero] using
    hd.continuousAt.continuousWithinAt.tendsto

private theorem i6_integral_neg_log_linear {k : ℝ} (hk : 0 < k) :
    (∫ x in (0 : ℝ)..1, -log x / (1 + k * x)) =
      (Li₂ (k / (1 + k)) + log (1 + k) ^ 2 / 2) / k := by
  have h := intervalIntegrable_and_integral_eq_of_nonneg
    (fun _ hx => i6_photonLogPrim_hasDerivAt hk hx.1)
    (fun x hx => by
      have hx0 := hx.1
      exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos hx0.le hx.2.le)) (by positivity))
    (i6_photonLogPrim_tendsto_zero k) (i6_photonLogPrim_tendsto_one hk)
  simpa only [sub_zero] using h.2

private theorem i6_integral_neg_log_affine_segment {p q : ℝ}
    (hp : 0 < p) (hpq : p < q) :
    (∫ y in Ioo (0 : ℝ) 1, -log (1 - y) / ((1 - y) * q + y * p)) =
      (Li₂ ((q - p) / q) + log (q / p) ^ 2 / 2) / (q - p) := by
  have hq : 0 < q := hp.trans hpq
  have hqp : 0 < q - p := sub_pos.mpr hpq
  have hk : 0 < (q - p) / p := div_pos hqp hp
  have hscale : ∀ x : ℝ, -log x / (x * q + (1 - x) * p) =
      p⁻¹ * (-log x / (1 + ((q - p) / p) * x)) := by
    intro x
    have h : x * q + (1 - x) * p = p * (1 + (q - p) / p * x) := by
      field_simp
      ring
    rw [h, div_eq_mul_inv, mul_inv, div_eq_mul_inv]
    ring
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  calc
    _ = ∫ y in (0 : ℝ)..1, (fun x => -log x / (x * q + (1 - x) * p)) (1 - y) := by
      apply intervalIntegral.integral_congr
      intro y _
      simp only [sub_sub_cancel]
    _ = ∫ x in (0 : ℝ)..1, -log x / (x * q + (1 - x) * p) := by
      simpa only [sub_self, sub_zero] using
        intervalIntegral.integral_comp_sub_left
          (a := 0) (b := 1) (fun x => -log x / (x * q + (1 - x) * p)) 1
    _ = _ := by
      simp_rw [hscale]
      rw [intervalIntegral.integral_const_mul, i6_integral_neg_log_linear hk]
      have h : 1 + (q - p) / p = q / p := by
        field_simp
        ring
      rw [h]
      have hh : (q - p) / p / (q / p) = (q - p) / q := by field_simp
      rw [hh]
      field_simp

private theorem i6_integral_log_affine_segment {p q K : ℝ} (hp : 0 < p) (hpq : p < q) :
    (∫ y in Ioo (0 : ℝ) 1, ((1 - y) * q + y * p)⁻¹ *
      (K - log (1 - y) - 3 * log ((1 - y) * q + y * p))) =
      (K * (log q - log p) - 3 / 2 * (log q ^ 2 - log p ^ 2) +
        Li₂ ((q - p) / q) + log (q / p) ^ 2 / 2) / (q - p) := by
  let H (y : ℝ) : ℝ := (1 - y) * q + y * p
  have he (y : ℝ) : H y = q + (p - q) * y := by unfold H; ring
  have hq : 0 < q := hp.trans hpq
  have hqp : p - q ≠ 0 := sub_ne_zero.mpr hpq.ne
  have hpos (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : 0 < H y := by
    have hg : 0 ≤ (1 - y) * q := mul_nonneg (sub_nonneg.mpr hy.2) hq.le
    have hh : 0 ≤ y * p := mul_nonneg hy.1 hp.le
    rcases eq_or_lt_of_le hy.1 with h | h
    · simp [H, ← h, hq]
    · exact add_pos_of_nonneg_of_pos hg (mul_pos h hp)
  have hc : ContinuousOn H (Icc 0 1) := by unfold H; fun_prop
  have hlogc : ContinuousOn (fun y => log (H y)) (Icc 0 1) :=
    hc.log fun y hy => (hpos y hy).ne'
  have hinvc : ContinuousOn (fun y => (H y)⁻¹) (Icc 0 1) :=
    hc.inv₀ fun y hy => (hpos y hy).ne'
  have hmaini : IntervalIntegrable (fun y => (K - 3 * log (H y)) / H y) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (continuousOn_const.sub (continuousOn_const.mul hlogc)).div hc
      (fun y hy => (hpos y hy).ne')
  have hmain :
      (∫ y in (0 : ℝ)..1, (K - 3 * log (H y)) / H y) =
        (K * (log q - log p) - 3 / 2 * (log q ^ 2 - log p ^ 2)) / (q - p) := by
    have hder (y : ℝ) (hy : y ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (fun y => (K * log (H y) - (3 / 2) * log (H y) ^ 2) / (p - q))
          ((K - 3 * log (H y)) / H y) y := by
      have hh : HasDerivAt H (p - q) y := by
        rw [show H = (fun x => q + (p - q) * x) from funext he]
        simpa only [mul_one] using (((hasDerivAt_id' y).const_mul (p - q)).const_add q)
      have hy' : y ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using hy
      have hd := hh.log (hpos y hy').ne'
      refine (((hd.const_mul K).sub ((hd.pow 2).const_mul (3 / 2))).div_const
        (p - q)).congr_deriv ?_
      field_simp [(hpos y hy').ne', hqp]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hmaini]
    simp only [H, sub_self, zero_mul, sub_zero, one_mul, zero_add, add_zero]
    field_simp [hqp, sub_ne_zero.mpr hpq.ne']
    ring
  have hsingi : IntervalIntegrable (fun y => -log (1 - y) / H y) volume 0 1 := by
    have hlog : IntervalIntegrable (fun y : ℝ => log (1 - y)) volume 0 1 := by
      simpa only [sub_self, sub_zero] using
        ((intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).comp_sub_left 1).symm
    rw [show (fun y => -log (1 - y) / H y) = fun y => (-log (1 - y)) * (H y)⁻¹ by
      funext y; exact div_eq_mul_inv _ _]
    apply IntervalIntegrable.mul_continuousOn hlog.neg
    rwa [uIcc_of_le zero_le_one]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  calc
    _ = ∫ y in (0 : ℝ)..1, (K - 3 * log (H y)) / H y + -log (1 - y) / H y := by
      apply intervalIntegral.integral_congr
      intro y _
      change (H y)⁻¹ * (K - log (1 - y) - 3 * log (H y)) = _
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add hmaini hsingi, hmain,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      unfold H
      rw [i6_integral_neg_log_affine_segment hp hpq, ← add_div]
      ring

/-- The four-dimensional integrand for the first derivative. -/
@[expose] noncomputable def i6ReducedLog (a c l n : ℝ) : ℝ :=
  let p := i6PhotonU0 a c l n * i6PhotonF1 a c l n
  let q := i6PhotonU1 a c l n * i6PhotonF0 a c l n
  let K := 4 * log (i6PhotonU0 a c l n) + 3 * log (i6PhotonU1 a c l n)
  if q = p then (K - 3 * log p + 1) / p else
    (K * (log q - log p) - 3 / 2 * (log q ^ 2 - log p ^ 2) +
      Li₂ ((q - p) / q) + log (q / p) ^ 2 / 2) / (q - p)

/-- The compact logarithmic moment, evaluated also where the affine denominators coincide. -/
theorem i6_integral_photon_log_eq {a c l n : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hl : 0 < l) (hn : 0 < n) :
    (∫ y in Ioo (0 : ℝ) 1, (i6PhotonH a c l n y)⁻¹ *
      (4 * log (i6PhotonU0 a c l n) + 3 * log (i6PhotonU1 a c l n) -
        log (1 - y) - 3 * log (i6PhotonH a c l n y))) = i6ReducedLog a c l n := by
  let p := i6PhotonU0 a c l n * i6PhotonF1 a c l n
  let q := i6PhotonU1 a c l n * i6PhotonF0 a c l n
  let K := 4 * log (i6PhotonU0 a c l n) + 3 * log (i6PhotonU1 a c l n)
  have hp : 0 < p := by unfold p i6PhotonF1 i6PhotonU0; positivity
  have hqp : 0 ≤ q - p := by rw [i6_photon_determinant]; exact sq_nonneg _
  change (∫ y in Ioo (0 : ℝ) 1, ((1 - y) * q + y * p)⁻¹ *
    (K - log (1 - y) - 3 * log ((1 - y) * q + y * p))) =
    if q = p then _ else _
  by_cases h : q = p
  · rw [ite_eq_left h, h, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hlogi : IntervalIntegrable (fun y : ℝ => log (1 - y)) volume 0 1 := by
      simpa only [sub_self, sub_zero] using
        ((intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).comp_sub_left 1).symm
    have hlog : ∫ y in (0 : ℝ)..1, log (1 - y) = -1 := by
      have he := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1) Real.log 1
      rw [sub_self, sub_zero, integral_log] at he
      simpa only [log_one, log_zero, mul_zero, sub_zero, zero_sub, add_zero] using he
    calc
      _ = p⁻¹ * ∫ y in (0 : ℝ)..1, (K - 3 * log p) - log (1 - y) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro y _
        dsimp only
        rw [show (1 - y) * p + y * p = p by ring]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const hlogi, hlog]
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul, div_eq_mul_inv]
        ring
  · rw [ite_eq_right h]
    exact i6_integral_log_affine_segment hp (lt_of_le_of_ne (sub_nonneg.mp hqp) (Ne.symm h))

/-- The first derivative as a four-dimensional dilogarithmic period. -/
theorem deriv_setEI6F_zero_eq_dilog :
    deriv setEI6F 0 =
      ((∫ w in {w : Fin 4 → ℝ | ∀ i, 0 < w i}, i6ReducedLog (w 0) (w 2) (w 3) (w 1) : ℝ) : ℂ) := by
  rw [deriv_setEI6F_zero_eq_reduced]
  congr 1
  apply setIntegral_congr_fun
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  · exact fun w hw => i6_integral_photon_log_eq (hw 0) (hw 2) (hw 3) (hw 1)

end QED.ThreeLoopE
