/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCRegBndGroups
public import QED.ChainProof.SetCKLPair
import QED.ChainProof.SetCRegBndLadderLimOut
import QED.ChainProof.SetCRegBndShareLim
import QED.ChainProof.SetCRegXFixedT
import QED.ChainProof.SetCKRegLIn
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The ladder and slope share at fixed spectral mass

The two radial placements have compensating tail and charge subtractions.
After taking the limits the radial masters give the two Stage K ladder terms.
-/

public section

open Real Filter Set Topology MeasureTheory
open QED.WickModel (Params)

namespace QED.ChainProof.SetCRegDisp

open QED.TwoLoop.UnitLLink QED.TwoLoop.VPUnit QED.ChainProof.SetCK QED.ChainProof.SetCUnitM

private theorem ladderH_ge_x (la : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    x ≤ ladderInnerMass 1 la x / x := by
  rw [le_div_iff₀ hx.1, ladderInnerMass]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2.le) (sq_nonneg la)]

private theorem ladderLeadingWeight_eq (la Y : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ladderLeadingWeight la Y x = (Y * x * (1 - x) / 2) / (ladderInnerMass 1 la x / x) := by
  have hh := hx.1.trans_le (ladderH_ge_x la hx)
  have hM : 0 < ladderInnerMass 1 la x := by
    simpa only [zero_mul] using (lt_div_iff₀ hx.1).1 hh
  unfold ladderLeadingWeight
  field_simp [hx.1.ne', hM.ne']

private theorem ladderLeadingWeight_bounds (la : ℝ) {Y x : ℝ}
    (hY : Y ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 ≤ ladderLeadingWeight la Y x ∧ ladderLeadingWeight la Y x ≤ 1 / 2 := by
  have hh := hx.1.trans_le (ladderH_ge_x la hx)
  have hx' : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
  rw [ladderLeadingWeight_eq la Y hx]
  refine ⟨div_nonneg (by positivity [hY.1, hx.1, hx']) hh.le, (div_le_iff₀ hh).2 ?_⟩
  have hp : Y * (1 - x) ≤ 1 := by
    simpa using mul_le_mul hY.2.le (show 1 - x ≤ 1 by linarith [hx.1]) hx' zero_le_one
  nlinarith only [mul_le_mul_of_nonneg_right hp hx.1.le, ladderH_ge_x la hx]

private theorem ladderLeadingShift_nonneg (la : ℝ) {Y x : ℝ}
    (hY : Y ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 ≤ ladderLeadingShift la Y x :=
  add_nonneg (shellArg_nonneg 1 (Ioo_subset_Icc_self hY))
    (mul_nonneg hY.1.le (hx.1.le.trans (ladderH_ge_x la hx)))

private theorem ladderLeading_sqrt_le (la : ℝ) {Y x : ℝ}
    (hY : Y ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    ladderLeadingWeight la Y x * √(ladderLeadingShift la Y x) ≤
      (1 / 2) * ((1 - Y) ^ (-(1 / 2) : ℝ) + 1) := by
  let h := ladderInnerMass 1 la x / x
  let w := ladderLeadingWeight la Y x
  have hh : 0 < h := hx.1.trans_le (ladderH_ge_x la hx)
  have h1Y : 0 < 1 - Y := sub_pos.mpr hY.2
  have ⟨hw0, hw⟩ := ladderLeadingWeight_bounds la hY hx
  have hA : √(shellArg 1 Y) ≤ (1 - Y) ^ (-(1 / 2) : ℝ) := by
    simp only [shellArg, one_pow, one_mul, QED.TwoLoop.UnitVPLink.photonVar]
    rw [sqrt_div (sq_nonneg Y), sqrt_sq hY.1.le, rpow_neg h1Y.le, ← sqrt_eq_rpow]
    simpa only [one_div] using div_le_div_of_nonneg_right hY.2.le (sqrt_nonneg (1 - Y))
  have hB : w * √(Y * h) ≤ 1 / 2 := by
    have hxh : x ≤ √h := (le_sqrt hx.1.le hh.le).2 (by
      nlinarith only [mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le), ladderH_ge_x la hx])
    have hYx : Y * (1 - x) ≤ 1 := by
      simpa using mul_le_mul hY.2.le (show 1 - x ≤ 1 by linarith [hx.1])
        (sub_nonneg.mpr hx.2.le) zero_le_one
    calc
      w * √(Y * h) ≤ w * √h :=
        mul_le_mul_of_nonneg_left (sqrt_le_sqrt (mul_le_of_le_one_left hh.le hY.2.le)) hw0
      _ = (Y * (1 - x) * x) / (2 * √h) := by
        rw [show w = (Y * x * (1 - x) / 2) / h from ladderLeadingWeight_eq la Y hx]
        have hs : 0 < √h := sqrt_pos.2 hh
        field_simp
        rw [sq_sqrt hh.le]
      _ ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_right hYx hx.1.le
        linarith
  have hA₀ : 0 ≤ shellArg 1 Y := shellArg_nonneg 1 (Ioo_subset_Icc_self hY)
  have hB₀ : 0 ≤ Y * h := mul_nonneg hY.1.le hh.le
  have hS : √(shellArg 1 Y + Y * h) ≤ √(shellArg 1 Y) + √(Y * h) := by
    apply (sqrt_le_left (by positivity)).2
    nlinarith only [sq_sqrt hA₀, sq_sqrt hB₀, mul_nonneg (sqrt_nonneg (shellArg 1 Y))
      (sqrt_nonneg (Y * h))]
  calc
    _ ≤ w * (√(shellArg 1 Y) + √(Y * h)) := mul_le_mul_of_nonneg_left hS hw0
    _ ≤ (1 / 2) * (1 - Y) ^ (-(1 / 2) : ℝ) + 1 / 2 := by
      rw [mul_add]
      exact add_le_add (mul_le_mul hw hA (sqrt_nonneg _) (by norm_num)) hB
    _ = _ := by ring

private theorem ladderTail_pointwise {mγ Λ T : ℝ}
    (hmγ : 0 < mγ) (hreg : mγ ≤ Λ) (hT : 0 < T) (la : ℝ) {Y x : ℝ}
    (hY : Y ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    ‖ladderLeadingWeight la Y x * (photonTail (vpPhotonT 1 mγ Λ T) (ladderLeadingShift la Y x) -
      photonTail (vpPhotonT 1 mγ Λ T) 0)‖ ≤
      (1 / √T) * ((1 - Y) ^ (-(1 / 2) : ℝ) + 1) := by
  let A := ladderLeadingShift la Y x
  have hA := ladderLeadingShift_nonneg la hY hx
  have hw := (ladderLeadingWeight_bounds la hY hx).1
  obtain ⟨h0, h1⟩ := photonTail_sub_le_log one_pos hmγ hreg hT hA
  simp only [one_pow, mul_one] at h1
  have hlog : log (1 + A / T) ≤ 2 * (√A / √T) := by
    have hs : 0 ≤ A / T := div_nonneg hA hT.le
    have he : 1 + A / T ≤ (1 + √(A / T)) ^ 2 := by
      nlinarith only [sqrt_nonneg (A / T), sq_sqrt hs]
    rw [← sqrt_div hA]
    calc
      _ ≤ log ((1 + √(A / T)) ^ 2) := log_le_log (by positivity) he
      _ = 2 * log (1 + √(A / T)) := by rw [log_pow]; norm_cast
      _ ≤ _ := by linarith only [log_le_sub_one_of_pos (show 0 < 1 + √(A / T) by positivity)]
  rw [norm_mul, Real.norm_of_nonneg hw, norm_sub_rev, Real.norm_of_nonneg h0]
  calc
    _ ≤ ladderLeadingWeight la Y x * (2 * (√A / √T)) :=
      mul_le_mul_of_nonneg_left (h1.trans hlog) hw
    _ = (2 / √T) * (ladderLeadingWeight la Y x * √A) := by ring
    _ ≤ (2 / √T) * ((1 / 2) * ((1 - Y) ^ (-(1 / 2) : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (ladderLeading_sqrt_le la hY hx) (by positivity)
    _ = _ := by ring

private theorem measurable_ladderLeadingWeight (la : ℝ) :
    Measurable fun p : ℝ × ℝ => ladderLeadingWeight la p.1 p.2 := by
  unfold ladderLeadingWeight ladderInnerMass
  fun_prop

private theorem measurable_ladderLeadingTail (mγ Λ T la : ℝ) :
    Measurable fun p : ℝ × ℝ =>
      photonTail (vpPhotonT 1 mγ Λ T) (ladderLeadingShift la p.1 p.2) := by
  have ha := measurable_shellArg 1
  have hs : Measurable fun p : ℝ × ℝ => ladderLeadingShift la p.1 p.2 := by
    unfold ladderLeadingShift ladderInnerMass
    fun_prop
  exact (measurable_photonTail_vp 1 mγ Λ).comp (measurable_const.prodMk hs)

private theorem integral_ladderLeadingWeight (la Y : ℝ) :
    (∫ x in (0 : ℝ)..1, ladderLeadingWeight la Y x) = Y / 2 * oneLoopF2 1 la := by
  unfold ladderLeadingWeight oneLoopF2
  simp only [one_pow, mul_one, intervalIntegral.integral_const_mul]

private theorem ladderInnerLeading_center_eq {mγ Λ T la : ℝ}
    (hmγ : 0 < mγ) (hreg : mγ ≤ Λ) (hT : 0 < T) :
    let R := vpPhotonT 1 mγ Λ T
    ladderInnerLeading R la - oneLoopF2 1 la / 4 * photonTail R 0 =
      ∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1,
        ladderLeadingWeight la Y x * (photonTail R (ladderLeadingShift la Y x) -
          photonTail R 0) := by
  let R := vpPhotonT 1 mγ Λ T
  let q := photonTail R 0
  let w : ℝ → ℝ → ℝ := ladderLeadingWeight la
  let f : ℝ → ℝ → ℝ := fun Y x => w Y x * photonTail R (ladderLeadingShift la Y x)
  let g : ℝ → ℝ → ℝ := fun Y x => w Y x * q
  let B := photonK mγ Λ / T * π
  have hΛ : 0 < Λ := hmγ.trans_le hreg
  have hq0 : 0 ≤ q := photonTail_nonneg hmγ hΛ hT one_pos le_rfl
  have hqB : q ≤ B := by
    simpa only [one_pow, mul_one] using photonTail_le hmγ hΛ hT one_pos (a := 0) le_rfl
  have hw := measurable_ladderLeadingWeight la
  have hf : Measurable fun p : ℝ × ℝ => f p.1 p.2 := hw.mul (measurable_ladderLeadingTail mγ Λ T la)
  have hg : Measurable fun p : ℝ × ℝ => g p.1 p.2 := hw.mul measurable_const
  have hfB {Y x : ℝ} (hY : Y ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
      ‖f Y x‖ ≤ B / 2 := by
    have ⟨hw0, hw1⟩ := ladderLeadingWeight_bounds la hY hx
    have hA := ladderLeadingShift_nonneg la hY hx
    have h0 := photonTail_nonneg hmγ hΛ hT one_pos hA
    have hB : photonTail R (ladderLeadingShift la Y x) ≤ B := by
      simpa only [one_pow, mul_one] using photonTail_le hmγ hΛ hT one_pos hA
    rw [Real.norm_of_nonneg (mul_nonneg hw0 h0)]
    exact (mul_le_mul hw1 hB h0 (by norm_num)).trans_eq (by ring)
  have hgB {Y x : ℝ} (hY : Y ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
      ‖g Y x‖ ≤ B / 2 := by
    have ⟨hw0, hw1⟩ := ladderLeadingWeight_bounds la hY hx
    rw [Real.norm_of_nonneg (mul_nonneg hw0 hq0)]
    exact (mul_le_mul hw1 hqB hq0 (by norm_num)).trans_eq (by ring)
  have hi (F : ℝ → ℝ → ℝ) (hF : Measurable fun p : ℝ × ℝ => F p.1 p.2)
      (hFB : ∀ Y ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ioo (0 : ℝ) 1, ‖F Y x‖ ≤ B / 2) :
      (∀ Y ∈ Ioo (0 : ℝ) 1, IntegrableOn (F Y) (Ioo 0 1)) ∧
        IntegrableOn (fun Y => ∫ x in Ioo (0 : ℝ) 1, F Y x) (Ioo 0 1) := by
    have hI : ∀ Y ∈ Ioo (0 : ℝ) 1, IntegrableOn (F Y) (Ioo 0 1) := by
      intro Y hY
      refine Measure.integrableOn_of_bounded (M := B / 2) (by simp)
        (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact hFB Y hY x hx
    refine ⟨hI, Measure.integrableOn_of_bounded (M := B / 2) (by simp)
      (hF.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Ioo (0 : ℝ) 1))).aestronglyMeasurable ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with Y hY
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae
      (f := F Y) (a := 0) (b := 1) (C := B / 2) ?_
    · simpa using h
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (1 : ℝ))] with x hx hx'
    rw [uIoc_of_le zero_le_one] at hx'
    exact hFB Y hY x ⟨hx'.1, lt_of_le_of_ne hx'.2 hx⟩
  obtain ⟨hif, hIf⟩ := hi f hf fun _ hY _ hx => hfB hY hx
  obtain ⟨hig, hIg⟩ := hi g hg fun _ hY _ hx => hgB hY hx
  have eqI (F : ℝ → ℝ → ℝ) :
      (∫ Y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, F Y x) =
        ∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, F Y x := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have heqg : (∫ Y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, g Y x) =
      oneLoopF2 1 la / 4 * q := by
    simp only [g, w, intervalIntegral.integral_mul_const, integral_ladderLeadingWeight]
    simp_rw [div_mul_eq_mul_div, mul_div_assoc]
    rw [intervalIntegral.integral_div, integral_id]
    ring
  change (∫ Y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, f Y x) -
    oneLoopF2 1 la / 4 * q = _
  rw [← heqg, eqI, eqI, ← integral_sub hIf hIg]
  refine setIntegral_congr_fun measurableSet_Ioo fun Y hY => ?_
  rw [← integral_sub (hif Y hY) (hig Y hY)]
  exact setIntegral_congr_fun measurableSet_Ioo fun x _ => by
    simp only [f, g, w, q, R, ← mul_sub]

private theorem limit_light_regulator {m : ℝ} :
    Tendsto (fun p : ℝ × ℝ => p.1 / m) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
  have h : Tendsto (fun p : ℝ × ℝ => p.1) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  simpa only [zero_div] using h.div_const m

private theorem leading_heavy_node {m T Y x : ℝ} (hm : 0 < m) (hT : 0 < T)
    (hy : Y ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun p : ℝ × ℝ =>
      let R := vpPhotonT 1 (p.1 / m) (p.2 / m) T
      ladderLeadingWeight (p.2 / m) Y x *
        (photonTail R (ladderLeadingShift (p.2 / m) Y x) - photonTail R 0))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
  let h := fun la => ladderInnerMass 1 la x / x
  let U := shellArg 1 Y
  let P := Y * x * (1 - x) / 2
  have hU : 0 ≤ U := shellArg_nonneg 1 (Ioo_subset_Icc_self hy)
  have hP : 0 ≤ P := by unfold P; positivity [hy.1, hx.1, sub_pos.mpr hx.2]
  have hH : Tendsto (fun p : ℝ × ℝ => h (p.2 / m)) (𝓝[>] 0 ×ˢ atTop) atTop := by
    have hm' : Tendsto (fun p : ℝ × ℝ => p.2 / m) (𝓝[>] 0 ×ˢ atTop) atTop :=
      (tendsto_div_const_atTop_of_pos hm).2 tendsto_snd
    have h₀ := ((tendsto_pow_atTop (n := 2) two_ne_zero).comp hm').const_mul_atTop
      (sub_pos.mpr hx.2)
    exact (tendsto_div_const_atTop_of_pos hx.1).2 (by
      simpa only [h, ladderInnerMass, one_pow, mul_one, Function.comp_apply] using
        tendsto_atTop_add_const_left _ (x ^ 2) h₀)
  let K := 2 * P / √T * √(U + Y)
  have hzero := (tendsto_const_nhds (x := K)).div_atTop (tendsto_sqrt_atTop.comp hH)
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [eventually_regRange one_pos 1, hH (Ici_mem_atTop (1 : ℝ))] with p hp hh
  let la := p.2 / m
  let A := ladderLeadingShift la Y x
  let w := ladderLeadingWeight la Y x
  have ha := div_pos hp.1 hm
  have hab := div_le_div_of_nonneg_right (hp.2.1.le.trans hp.2.2.le) hm.le
  have hw := (ladderLeadingWeight_bounds la hy hx).1
  have hA := ladderLeadingShift_nonneg la hy hx
  obtain ⟨h0, h1⟩ := photonTail_sub_le_log one_pos ha hab hT hA
  simp only [one_pow, mul_one] at h1
  have he : A ≤ (U + Y) * h la := by
    change U + Y * h la ≤ (U + Y) * h la
    rw [add_mul]
    exact add_le_add_left (le_mul_of_one_le_right hU hh) _
  have hlog : log (1 + A / T) ≤ 2 * (√A / √T) := by
    have hd := div_nonneg hA hT.le
    have hs : 1 + A / T ≤ (1 + √(A / T)) ^ 2 := by
      nlinarith only [Real.sqrt_nonneg (A / T), Real.sq_sqrt hd]
    rw [← Real.sqrt_div hA]
    calc
      _ ≤ log ((1 + √(A / T)) ^ 2) := log_le_log (by positivity) hs
      _ = 2 * log (1 + √(A / T)) := by rw [Real.log_pow]; norm_cast
      _ ≤ _ := by linarith only [log_le_sub_one_of_pos (by positivity : 0 < 1 + √(A / T))]
  rw [norm_mul, Real.norm_of_nonneg hw, norm_sub_rev, Real.norm_of_nonneg h0]
  have hB := Real.sqrt_le_sqrt he
  rw [Real.sqrt_mul (add_nonneg hU hy.1.le)] at hB
  have hH' : 0 < h la := zero_lt_one.trans_le hh
  have hh' : 0 < √(h la) := Real.sqrt_pos.2 hH'
  calc
    _ ≤ w * (2 * (√A / √T)) := mul_le_mul_of_nonneg_left (h1.trans hlog) hw
    _ ≤ w * (2 * (√(U + Y) * √(h la) / √T)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hB (Real.sqrt_nonneg T))
          (by norm_num)) hw
    _ = _ := by
      have he : √(h la) / h la = 1 / √(h la) := by
        field_simp [hH'.ne', hh'.ne']
        exact Real.sq_sqrt hH'.le
      dsimp only [w]
      rw [ladderLeadingWeight_eq la Y hx]
      change P / h la * (2 * (√(U + Y) * √(h la) / √T)) = K / √(h la)
      calc
        _ = K * (√(h la) / h la) := by unfold K; ring
        _ = _ := by rw [he, mul_one_div]

private theorem tendsto_ladder_inner_leading_centered {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    (heavy : Bool) :
    Tendsto (fun p : ℝ × ℝ =>
      let R := vpPhotonT 1 (p.1 / m) (p.2 / m) T
      let la := if heavy then p.2 / m else p.1 / m
      ladderInnerLeading R la - oneLoopF2 1 la / 4 * photonTail R 0)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1,
        if heavy then 0 else
        -(ladderLeadingWeight 0 Y x * log (1 + ladderLeadingShift 0 Y x / T)))) := by
  let F := fun (p : ℝ × ℝ) Y x =>
    let R := vpPhotonT 1 (p.1 / m) (p.2 / m) T
    let la := if heavy then p.2 / m else p.1 / m
    ladderLeadingWeight la Y x * (photonTail R (ladderLeadingShift la Y x) - photonTail R 0)
  let B := fun Y : ℝ => (1 / √T) * ((1 - Y) ^ (-(1 / 2) : ℝ) + 1)
  have hP : IntervalIntegrable (fun Y : ℝ => (1 - Y) ^ (-(1 / 2) : ℝ)) volume 0 1 := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (r := -(1 / 2 : ℝ)) (by norm_num)).symm.comp_sub_left 1
    rwa [sub_self, sub_zero] at h
  have hB : IntegrableOn B (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      ((hP.add intervalIntegrable_const).const_mul _)
  have h : Tendsto (fun p => ∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, F p Y x)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1,
        if heavy then 0 else
        -(ladderLeadingWeight 0 Y x * log (1 + ladderLeadingShift 0 Y x / T)))) := by
    refine tendsto_setC_iterated_unit_integral (f := F) hB
      (integrableOn_const (C := (0 : ℝ)) (by simp))
      (Eventually.of_forall fun p => ?_) ?_ ?_
    · let a := p.1 / m
      let b := p.2 / m
      let la := if heavy then b else a
      exact (measurable_ladderLeadingWeight la).mul
        ((measurable_ladderLeadingTail a b T la).sub measurable_const)
    · filter_upwards [eventually_regRange one_pos 1] with p hp
      intro Y hy x hx
      rw [add_zero]
      exact ladderTail_pointwise (div_pos hp.1 hm)
        (div_le_div_of_nonneg_right (hp.2.1.le.trans hp.2.2.le) hm.le) hT _ hy hx
    · intro Y hy x hx
      cases heavy
      · have hA : Continuous (fun la => ladderLeadingShift la Y x) := by
          unfold ladderLeadingShift ladderInnerMass
          fun_prop
        have hw : ContinuousAt (fun la => ladderLeadingWeight la Y x) 0 := by
          unfold ladderLeadingWeight
          exact continuousAt_const.mul (continuousAt_const.div
            (by unfold ladderInnerMass; fun_prop)
            (by simp [ladderInnerMass, hx.1.ne']))
        have hA' := (hA.tendsto 0).comp (limit_light_regulator (m := m))
        have hw' := hw.tendsto.comp (limit_light_regulator (m := m))
        have h := tendsto_vpPhotonTail_diff_moving hm hT
          (ladderLeadingShift_nonneg 0 hy hx) hA'
          (Eventually.of_forall fun p => ladderLeadingShift_nonneg (p.1 / m) hy hx)
        refine ((hw'.mul h).neg).congr fun p => ?_
        simp only [F, Function.comp_def, Bool.false_eq_true, ↓reduceIte]
        ring
      · exact leading_heavy_node hm hT hy hx
  refine h.congr' ?_
  filter_upwards [eventually_regRange one_pos 1] with p hp
  exact (ladderInnerLeading_center_eq (div_pos hp.1 hm)
    (div_le_div_of_nonneg_right (hp.2.1.le.trans hp.2.2.le) hm.le) hT).symm

private theorem ladderPole_regular_integral {P c Q h M : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hM : 0 < M) :
    (∫ z in Ioi (0 : ℝ), P *
      (8 * c * masterK2 M h (z + c) - 9 * c ^ 2 * masterK3 M h (z + c) +
        Q * masterK4 M h (z + c) - Q * c * masterK5 M h (z + c))) =
      gForm P c Q h M (log (M + c * h)) (log (1 + M / (c * h))) +
        (P / h) * log (M + c * h) := by
  have I2 := (hasIoiInt_master2 hM hh hc).const_mul (8 * c)
  have I3 := (hasIoiInt_master3 hM hh hc).const_mul (9 * c ^ 2)
  have I4 := (hasIoiInt_master4 hM hh hc).const_mul Q
  have I5 := (hasIoiInt_master5 hM hh hc).const_mul (Q * c)
  rw [((I2.sub I3 |>.add I4 |>.sub I5).const_mul P).2]
  rw [gForm_eq_masters hM hh hc (by positivity)]
  ring

private theorem outer_ladder_model_node {T Y x : ℝ} (ht : 0 < T)
    (hy : Y ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    ladderOuterLimitLeading T Y x +
        (∫ w in Ioi (Y * (1 - Y)), ladderOuterLimitResidual T Y x w) =
      ladderGm (√T) 0 Y x + (Y / 2 * log (1 - Y)) * (x ^ 2 / (shellArg 1 x + T)) := by
  let c := Y * (1 - Y)
  let d := 1 - x
  let h := ladderInnerMass 1 (√T) x / x
  let M := Y ^ 2
  let P := Y * x * d / 2
  let Q := x * ((3 * Y - 2) + (4 * Y - Y ^ 2 - 2) * ((1 - x) / x) -
    2 * (Y * (1 - Y)) * ((1 - x) / x) ^ 2)
  let s := shellArg 1 x
  let A := ladderOuterShift 0 Y x
  let K := A / c
  have hd : 0 < d := sub_pos.mpr hx.2
  have hc : 0 < c := mul_pos hy.1 (sub_pos.mpr hy.2)
  have hM : 0 < M := sq_pos_of_pos hy.1
  have hh : 0 < h := ladderH_pos (Real.sqrt_pos.2 ht) hx
  have hs : 0 < s := by
    simp only [s, shellArg, QED.TwoLoop.UnitVPLink.photonVar, one_pow, one_mul]
    exact div_pos (sq_pos_of_pos hx.1) hd
  have hA : A = x * M / d := by simp [A, ladderOuterShift, M, d]
  have hq : Q = x * (3 * Y - 2) + (1 - x) * (4 * Y - Y ^ 2 - 2) -
      2 * c * (1 - x) ^ 2 / x := by dsimp [Q, c]; field_simp [hx.1.ne']
  have hD : s + T = (x / d) * h := by
    simp only [s, shellArg, QED.TwoLoop.UnitVPLink.photonVar, one_pow, one_mul,
      h, ladderInnerMass, mul_one, Real.sq_sqrt ht.le]
    change x ^ 2 / d + T = x / d * ((x ^ 2 + d * T) / x)
    field_simp [hx.1.ne', hd.ne']
  have hr : (∫ w in Ioi c, ladderOuterLimitResidual T Y x w) =
      gForm P c Q h M (log (M + c * h)) (log (1 + M / (c * h))) +
        (P / h) * log (M + c * h) := by
    rw [← ladderPole_regular_integral hc hh hM, ← photonTail_eq_Ioi, photonTail]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro z hz
    have hz' : 0 < c + z := add_pos hc hz
    have hden : 0 < M + (c + z) * h := by positivity
    have e : s + A / (c + z) + T = (x / (d * (c + z))) * (M + (c + z) * h) := by
      rw [hA, add_right_comm, hD]
      field_simp [hd.ne', hz'.ne']
      ring
    simp only [ladderOuterLimitResidual]
    change (Y * x ^ 2 / (2 * (c + z))) * (8 * (c / (c + z)) - 9 * (c / (c + z)) ^ 2) *
        (1 / (s + A / (c + z) + T)) -
      Y * x ^ 3 / (2 * d * (c + z) ^ 2) *
        ((_ : ℝ) * (1 - c / (c + z))) * (-(1 / (s + A / (c + z) + T) ^ 2)) = _
    rw [← hq, e, add_comm c z]
    simp only [masterK2, masterK3, masterK4, masterK5]
    field_simp [hd.ne', (add_pos hz hc).ne', hx.1.ne', show M + (z + c) * h ≠ 0 from
      by simpa only [add_comm z c] using hden.ne']
    unfold P d
    ring
  have hlog : log ((1 - Y) / M) - log (1 + (s + T) / K) =
      log (1 - Y) - log (M + c * h) := by
    have e : 1 + (s + T) / K = (M + c * h) / M := by
      rw [show K = A / c from rfl, hA, hD]
      field_simp [hd.ne', hx.1.ne', hM.ne']
    rw [e, Real.log_div (sub_pos.mpr hy.2).ne' hM.ne',
      Real.log_div (add_pos hM (mul_pos hc hh)).ne' hM.ne']
    ring
  have hw : Y * x ^ 2 / 2 / (s + T) = P / h := by
    rw [hD]
    dsimp only [P]
    field_simp [hx.1.ne', hh.ne', hd.ne']
  have hl : ladderOuterLimitLeading T Y x = (P / h) * (log (1 - Y) - log (M + c * h)) := by
    change Y * x ^ 2 / 2 * ((log ((1 - Y) / M) - log (1 + (s + T) / K)) / (s + T)) = _
    rw [hlog, ← mul_div_assoc, mul_div_right_comm, hw]
  rw [hl, hr, ladderGm_eq_form, ← hw]
  have eM : ladderInnerMass 1 0 Y = M := by simp [M, ladderInnerMass]
  rw [eM]
  change _ = gForm P c Q h M (log (M + c * h)) (log (1 + M / (c * h))) + _
  ring

private theorem inner_ladder_model_node {T Y x : ℝ} (ht : 0 < T)
    (hy : Y ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    -(ladderLeadingWeight 0 Y x * log (1 + ladderLeadingShift 0 Y x / T)) +
        ladderInnerLimitCentered T Y x =
      lInR T 0 Y x + (Y / 2 * (1 - x)) * log ((1 - Y) * T) := by
  let d := 1 - Y
  let c := Y * d
  let M := ladderInnerMass 1 (√T) Y
  let P := Y * x * (1 - x) / 2
  let Q := x * ((3 * Y - 2) + (4 * Y - Y ^ 2 - 2) * ((1 - x) / x) -
    2 * (Y * (1 - Y)) * ((1 - x) / x) ^ 2)
  have hd : 0 < d := sub_pos.mpr hy.2
  have hc : 0 < c := mul_pos hy.1 hd
  have hM : 0 < M := ladderInnerMass_pos one_pos (Real.sqrt_pos.2 ht) (Ioo_subset_Icc_self hy)
  have eM : M = Y ^ 2 + d * T := by
    simp only [M, d, ladderInnerMass, one_pow, mul_one, Real.sq_sqrt ht.le]
  have eh : ladderInnerMass 1 0 x / x = x := by simp [ladderInnerMass, pow_two, hx.1.ne']
  have hq : Q = x * (3 * Y - 2) + (1 - x) * (4 * Y - Y ^ 2 - 2) -
      2 * c * (1 - x) ^ 2 / x := by dsimp [Q, c, d]; field_simp [hx.1.ne']
  have hr : (∫ z in Ioi (0 : ℝ), ladderInnerLimitResidual T Y x z) =
      gForm P c Q x M (log (M + c * x)) (log (1 + M / (c * x))) +
        (P / x) * log (M + c * x) := by
    rw [← ladderPole_regular_integral hc hx.1 hM]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro z hz
    have hz' : 0 < z + c := add_pos hz hc
    have hden : 0 < M + (z + c) * x := by positivity [hx.1]
    have e : (Y ^ 2 + (z + c) * x) / d + T = (M + (z + c) * x) / d := by
      rw [eM]
      field_simp [hd.ne']
      ring
    change P / d * (8 * (c / (z + c)) - 9 * (c / (z + c)) ^ 2) *
        (1 / ((Y ^ 2 + (z + c) * x) / d + T)) -
      P / d ^ 2 * ((_ : ℝ) * (1 - c / (z + c))) *
        (-(1 / ((Y ^ 2 + (z + c) * x) / d + T) ^ 2)) = _
    rw [← hq, e]
    simp only [masterK2, masterK3, masterK4, masterK5]
    field_simp [hd.ne', hz'.ne', hden.ne']
    ring
  have es : shellArg 1 Y = Y ^ 2 / d := by
    simp only [shellArg, QED.TwoLoop.UnitVPLink.photonVar, one_pow, one_mul, d]
  have hlog : log (1 + ladderLeadingShift 0 Y x / T) =
      log (M + c * x) - log (d * T) := by
    have e : 1 + ladderLeadingShift 0 Y x / T = (M + c * x) / (d * T) := by
      rw [ladderLeadingShift, eh, es, eM]
      dsimp only [c]
      field_simp [ht.ne', hd.ne']
      ring
    rw [e, log_div (add_pos hM (mul_pos hc hx.1)).ne' (mul_pos hd ht).ne']
  have hw : ladderLeadingWeight 0 Y x = Y / 2 * (1 - x) := by
    rw [ladderLeadingWeight_eq 0 Y hx, eh]
    field_simp [hx.1.ne']
  have hw' : P / x = Y / 2 * (1 - x) := by
    dsimp only [P]
    field_simp [hx.1.ne']
  rw [hlog, hw, ladderInnerLimitCentered, hr, hw', lInR, ladderGm_eq_form, eh]
  change _ = gForm P c Q x M (log (M + c * x)) (log (1 + M / (c * x))) - _ + _
  have hMs : ladderInnerMass 1 0 x = x ^ 2 := by simp [ladderInnerMass]
  have hel : shellArg 1 Y + T = M / d := by rw [es, eM]; field_simp [hd.ne']
  rw [lT1, hMs, hel]
  change _ = _ - -(Y * (Y * d) * x * (1 - x) ^ 3 / (M * x ^ 2)) + Y / 2 * (1 - x) * log (d * T)
  field_simp [hx.1.ne', hM.ne']
  ring

private theorem ladder_model_integrate {f g model : ℝ → ℝ → ℝ} {D J K : ℝ → ℝ}
    (hD : IntervalIntegrable D volume 0 1)
    (hf : Measurable (Function.uncurry f))
    (hB : ∀ Y ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ioo (0 : ℝ) 1, |f Y x| ≤ D Y)
    (hm₁ : ∀ Y ∈ Ioo (0 : ℝ) 1, IntervalIntegrable (model Y) volume 0 1)
    (hm₂ : IntervalIntegrable (fun Y => ∫ x in (0 : ℝ)..1, model Y x) volume 0 1)
    (hJ : IntervalIntegrable J volume 0 1) (hK : IntervalIntegrable K volume 0 1)
    (he : ∀ Y ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ioo (0 : ℝ) 1, f Y x + g Y x = model Y x + J Y * K x) :
    (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, f Y x) +
        (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, g Y x) =
      (∫ Y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, model Y x) +
        (∫ Y in (0 : ℝ)..1, J Y) * (∫ x in (0 : ℝ)..1, K x) := by
  let U := Ioo (0 : ℝ) 1
  have intc (u : ℝ → ℝ) : (∫ x in (0 : ℝ)..1, u x) = ∫ x in U, u x := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have intI {u : ℝ → ℝ} (hu : IntervalIntegrable u volume 0 1) :
      IntegrableOn u U := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hu
  have hbound (Y : ℝ) (hy : Y ∈ U) :
      ∀ᵐ x ∂volume.restrict U, ‖f Y x‖ ≤ D Y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simpa only [Real.norm_eq_abs] using hB Y hy x hx
  have hfi (Y : ℝ) (hy : Y ∈ U) : IntegrableOn (f Y) U :=
    (integrableOn_const (by simp [U])).mono' (hf.comp measurable_prodMk_left).aestronglyMeasurable
      (hbound Y hy)
  have hfo : IntegrableOn (fun Y => ∫ x in U, f Y x) U := by
    refine (intI hD).mono' (hf.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict U)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with Y hy
    have hh := norm_integral_le_of_norm_le (g := fun _ => D Y)
      (integrableOn_const (by simp [U])) (hbound Y hy)
    simpa [U] using hh
  have hsplit (Y : ℝ) (hy : Y ∈ U) :
      (∫ x in U, g Y x) =
        (∫ x in U, model Y x) + J Y * (∫ x in U, K x) - ∫ x in U, f Y x := by
    have hi := intI (hm₁ Y hy)
    have hK' := (intI hK).const_mul (J Y)
    calc
      _ = ∫ x in U, model Y x + J Y * K x - f Y x := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro x hx
        have h := he Y hy x hx
        linarith only [h]
      _ = _ := by
        have hI : IntegrableOn (fun x => model Y x + J Y * K x) U := hi.add hK'
        rw [integral_sub hI (hfi Y hy), integral_add hi hK', integral_const_mul]
  have h : (∫ Y in U, ∫ x in U, g Y x) =
      (∫ Y in U, (∫ x in U, model Y x) + J Y * (∫ x in U, K x) - ∫ x in U, f Y x) :=
    setIntegral_congr_fun measurableSet_Ioo hsplit
  have hmodel : IntegrableOn (fun Y => ∫ x in U, model Y x) U := by
    simpa only [← intc] using intI hm₂
  have hJ' := (intI hJ).mul_const (∫ x in U, K x)
  have hI : IntegrableOn (fun Y => (∫ x in U, model Y x) + J Y * (∫ x in U, K x)) U :=
    hmodel.add hJ'
  rw [h, integral_sub hI hfo, integral_add hmodel hJ', integral_mul_const]
  simp_rw [intc]
  ring

private theorem outer_ladder_model_integral {T : ℝ} (ht : 0 < T) :
    (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, ladderOuterLimitLeading T Y x) +
      (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1,
        ∫ w in Ioi (Y * (1 - Y)), ladderOuterLimitResidual T Y x w) =
      lOuter T + (9 / 8) * oneLoopF2 1 √T := by
  have hlog : IntervalIntegrable Real.log volume 0 1 := intervalIntegral.intervalIntegrable_log'
  have hlog' : IntervalIntegrable (fun Y : ℝ => log (1 - Y)) volume 0 1 := by
    simpa only [sub_self, sub_zero] using hlog.symm.comp_sub_left (1 : ℝ)
  let J := fun Y : ℝ => Y / 2 * log (1 - Y)
  let K := fun x : ℝ => x ^ 2 / (shellArg 1 x + T)
  let D := fun Y : ℝ => (-log (1 - Y) - 2 * log Y) / T + 1
  have hD : IntervalIntegrable D volume 0 1 :=
    (((hlog'.neg).sub (hlog.const_mul 2)).div_const _).add intervalIntegrable_const
  have hJ : IntervalIntegrable J volume 0 1 := hlog'.continuousOn_mul (by fun_prop)
  have hmK : Measurable K := (measurable_id.pow_const (2 : ℕ)).div
    ((measurable_shellArg 1).add_const T)
  have hK : IntervalIntegrable K volume 0 1 := by
    refine (intervalIntegrable_of_abs_le hmK (intervalIntegrable_const (c := 1 / T)) ?_).1
    intro x hx
    have hs := shellArg_nonneg 1 (Ioo_subset_Icc_self hx)
    dsimp only [K]
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (add_nonneg hs ht.le))]
    exact (div_le_div_of_nonneg_right (pow_le_one₀ hx.1.le hx.2.le) (add_nonneg hs ht.le)).trans
      (one_div_le_one_div_of_le ht (le_add_of_nonneg_left hs))
  have eJ : (∫ Y in (0 : ℝ)..1, J Y) = -(3 / 8) := by
    have h := hlog'.continuousOn_mul (g := fun Y : ℝ => 1 - 2 * Y) (by fun_prop)
    calc
      _ = ∫ Y in (0 : ℝ)..1, 1 / 4 * (log (1 - Y) - (1 - 2 * Y) * log (1 - Y)) :=
        intervalIntegral.integral_congr fun Y _ => by unfold J; ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hlog' h,
          QED.TwoLoop.UnitSCLimit.integral_log_one_sub_unit,
          QED.TwoLoop.UnitSCLimit.integral_one_sub_two_mul_log_one_sub]
        norm_num
  have eK : (∫ x in (0 : ℝ)..1, K x) = oneLoopF2 1 √T := by
    unfold K oneLoopF2
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [QED.TwoLoop.UnitVPLink.ae_ne_one] with x hx₁ _
    simp only [shellArg, QED.TwoLoop.UnitVPLink.photonVar, ladderInnerMass,
      one_pow, mul_one, one_mul,
      Real.sq_sqrt ht.le]
    rw [div_add' _ _ _ (sub_ne_zero.mpr hx₁.symm), div_div_eq_mul_div]
    ring
  have hM : Measurable (Function.uncurry (ladderOuterLimitLeading T)) := by
    unfold Function.uncurry ladderOuterLimitLeading shellArg
      QED.TwoLoop.UnitVPLink.photonVar ladderOuterShift
    dsimp only
    fun_prop
  have hB (Y : ℝ) (hy : Y ∈ Ioo 0 1) (x : ℝ) (hx : x ∈ Ioo 0 1) :
      |ladderOuterLimitLeading T Y x| ≤ D Y := by
    let s := shellArg 1 x
    let c := Y * (1 - Y)
    let W := Y * x ^ 2 / 2
    let A := ladderOuterShift 0 Y x / c
    let L := log ((1 - Y) / Y ^ 2)
    let N := (s + T) / A
    have hd := sub_pos.mpr hy.2
    have hx' := sub_pos.mpr hx.2
    have hc : 0 < c := mul_pos hy.1 hd
    have eA : A = x * Y ^ 2 / ((1 - x) * c) := by
      simp only [A, ladderOuterShift, zero_pow two_ne_zero, mul_zero, add_zero, div_div]
    have hA : 0 < A := by
      rw [eA]
      exact div_pos (mul_pos hx.1 (sq_pos_of_pos hy.1)) (mul_pos hx' hc)
    have hs : 0 ≤ s := shellArg_nonneg 1 (Ioo_subset_Icc_self hx)
    have hS := add_pos_of_nonneg_of_pos hs ht
    have hw : 0 ≤ W := by unfold W; positivity [hy.1]
    have hw1 : W ≤ 1 := by
      have hh := mul_le_mul hy.2.le (pow_le_one₀ hx.1.le hx.2.le (n := 2)) (sq_nonneg x) zero_le_one
      dsimp only [W]
      linarith only [hh]
    have hl := Real.log_nonpos hd.le (sub_le_self 1 hy.1.le)
    have hly := Real.log_nonpos hy.1.le hy.2.le
    have hL : |L| ≤ -log (1 - Y) - 2 * log Y := by
      unfold L
      rw [Real.log_div hd.ne' (sq_pos_of_pos hy.1).ne', Real.log_pow]
      push_cast
      exact (abs_sub _ _).trans_eq (by
        rw [abs_of_nonpos hl, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hly)]
        ring)
    have hN : 0 ≤ N := div_nonneg hS.le hA.le
    have hnl := log_nonneg (le_add_of_nonneg_right hN)
    have hn := Real.log_le_sub_one_of_pos (show 0 < 1 + N by positivity)
    have hNlog : log (1 + N) ≤ N := by linarith only [hn]
    have ha : W / (s + T) * N ≤ 1 := by
      have ew : W / (s + T) * N = x * (1 - x) * (1 - Y) / 2 := by
        unfold N
        rw [eA]
        dsimp only [W, c]
        field_simp [hx.1.ne', hy.1.ne', hd.ne', hx'.ne', hS.ne']
      rw [ew]
      have h := mul_le_mul hx.2.le (sub_le_self 1 hx.1.le) hx'.le zero_le_one
      have hg := mul_le_mul (by simpa only [one_mul] using h : x * (1 - x) ≤ 1)
        (sub_le_self 1 hy.1.le) hd.le zero_le_one
      nlinarith only [hg]
    change |W * ((L - log (1 + N)) / (s + T))| ≤ D Y
    rw [← mul_div_assoc, mul_div_right_comm, abs_mul,
      abs_of_nonneg (div_nonneg hw hS.le)]
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (div_nonneg hw hS.le)).trans ?_
    rw [mul_add, abs_of_nonneg hnl]
    exact add_le_add (mul_le_mul ((div_le_div_of_nonneg_right hw1 hS.le).trans
      (one_div_le_one_div_of_le ht (le_add_of_nonneg_left hs))) hL (abs_nonneg _) (by positivity))
      ((mul_le_mul_of_nonneg_left hNlog (div_nonneg hw hS.le)).trans ha) |>.trans_eq (by
        unfold D
        ring)
  rw [ladder_model_integrate hD hM hB
    (fun Y hy => intervalIntegrable_ladderGm_outer ht (by norm_num : (0 : ℝ) ^ 2 ≤ 1) hy)
    (intervalIntegrable_integral_ladderGm_outer ht (by norm_num : (0 : ℝ) ^ 2 ≤ 1))
    hJ hK (fun _ hy _ hx => outer_ladder_model_node ht hy hx), eJ, eK, lOuter]
  ring

private theorem intervalIntegrable_ladder_log_prod {T : ℝ} (ht : 0 < T) :
    IntervalIntegrable (fun Y : ℝ => log ((1 - Y) * T)) volume 0 1 := by
  have hlog : IntervalIntegrable Real.log volume 0 1 := intervalIntegral.intervalIntegrable_log'
  have hlog' : IntervalIntegrable (fun x : ℝ => log (1 - x)) volume 0 1 := by
    simpa only [sub_self, sub_zero] using hlog.symm.comp_sub_left (1 : ℝ)
  refine (hlog'.add (intervalIntegrable_const (c := log T))).congr_ae ?_
  filter_upwards [ae_restrict_of_ae QED.TwoLoop.UnitVPLink.ae_ne_one] with x hx₁
  rw [Real.log_mul (sub_ne_zero.mpr hx₁.symm) ht.ne']

private theorem inner_ladder_model_integral {T : ℝ} (hT : 1 ≤ T) :
    (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1,
        -(ladderLeadingWeight 0 Y x * log (1 + ladderLeadingShift 0 Y x / T))) +
      (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, ladderInnerLimitCentered T Y x) =
      (∫ Y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, lInR T 0 Y x) +
        ∫ Y in (0 : ℝ)..1, Y / 4 * log ((1 - Y) * T) := by
  have ht := zero_lt_one.trans_le hT
  let J := fun Y : ℝ => Y / 2 * log ((1 - Y) * T)
  let K := fun x : ℝ => 1 - x
  let D := fun Y : ℝ => log 3 - log (1 - Y)
  let f := fun Y x => -(ladderLeadingWeight 0 Y x * log (1 + ladderLeadingShift 0 Y x / T))
  have hlog : IntervalIntegrable Real.log volume 0 1 := intervalIntegral.intervalIntegrable_log'
  have hlog' : IntervalIntegrable (fun x : ℝ => log (1 - x)) volume 0 1 := by
    simpa only [sub_self, sub_zero] using hlog.symm.comp_sub_left (1 : ℝ)
  have hD : IntervalIntegrable D volume 0 1 := intervalIntegrable_const.sub hlog'
  have hJ : IntervalIntegrable J volume 0 1 :=
    (intervalIntegrable_ladder_log_prod ht).continuousOn_mul (by fun_prop)
  have hK : IntervalIntegrable K volume 0 1 :=
    (show Continuous K by unfold K; fun_prop).intervalIntegrable _ _
  have eK : (∫ x in (0 : ℝ)..1, K x) = 1 / 2 := by
    rw [show K = (fun x : ℝ => 1 - x) from rfl, intervalIntegral.integral_sub
      intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id]
    norm_num
  have hM : Measurable (Function.uncurry f) := by
    unfold Function.uncurry f ladderLeadingWeight ladderLeadingShift ladderInnerMass
      shellArg QED.TwoLoop.UnitVPLink.photonVar
    fun_prop
  have hB (Y : ℝ) (hy : Y ∈ Ioo 0 1) (x : ℝ) (hx : x ∈ Ioo 0 1) :
      |f Y x| ≤ D Y := by
    let A := ladderLeadingShift 0 Y x
    let d := 1 - Y
    have hd : 0 < d := sub_pos.mpr hy.2
    have hA := ladderLeadingShift_nonneg 0 hy hx
    have harg : 1 + A / T = (d * T + Y ^ 2 + d * Y * x) / (d * T) := by
      have e : ladderInnerMass 1 0 x / x = x := by simp [ladderInnerMass, hx.1.ne', pow_two]
      simp only [A, ladderLeadingShift, e, shellArg, QED.TwoLoop.UnitVPLink.photonVar,
        one_pow, one_mul]
      change 1 + (Y ^ 2 / d + Y * x) / T = _
      field_simp [hd.ne', ht.ne']
      ring
    have hbound : 1 + A / T ≤ 3 / d := by
      have hY2 : Y ^ 2 ≤ 1 := pow_le_one₀ hy.1.le hy.2.le
      have hd1 : d ≤ 1 := sub_le_self 1 hy.1.le
      have hdT := mul_le_of_le_one_left ht.le hd1
      have hdY := mul_le_mul hd1 hy.2.le hy.1.le zero_le_one
      rw [one_mul] at hdY
      have hterm : d * Y * x ≤ 1 :=
        (mul_le_of_le_one_right (mul_nonneg hd.le hy.1.le) hx.2.le).trans hdY
      rw [harg, div_le_div_iff₀ (mul_pos hd ht) hd]
      have hnum : d * T + Y ^ 2 + d * Y * x ≤ 3 * T :=
        by linarith only [hdT, hY2, hterm, hT]
      have hh := mul_le_mul_of_nonneg_right hnum hd.le
      simpa only [mul_assoc, mul_comm T d] using hh
    have hL : 0 ≤ log (1 + A / T) := log_nonneg (le_add_of_nonneg_right (div_nonneg hA ht.le))
    obtain ⟨hw, hw'⟩ := ladderLeadingWeight_bounds 0 hy hx
    change |-(ladderLeadingWeight 0 Y x * log (1 + A / T))| ≤ _
    rw [abs_neg, abs_of_nonneg (mul_nonneg hw hL)]
    refine (mul_le_of_le_one_left hL (hw'.trans (by norm_num))).trans ?_
    unfold D
    rw [← log_div (by norm_num) hd.ne']
    exact log_le_log (by positivity) hbound
  have hh := ladder_model_integrate hD hM hB
    (fun Y hy => (intervalIntegrable_lInR (lam := 0) ht hy).1)
    (intervalIntegrable_integral_lInR (lam := 0) ht) hJ hK
    (g := ladderInnerLimitCentered T)
    (fun Y hy x hx => by
      unfold f J K
      rw [inner_ladder_model_node ht hy hx]
      ring)
  rw [hh, eK, ← intervalIntegral.integral_mul_const]
  congr 1
  apply intervalIntegral.integral_congr
  intro Y _
  unfold J
  ring

private theorem ladder_inner_stage_value {T : ℝ} (ht : 0 < T) :
    lInner T = (∫ Y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, lInR T 0 Y x) +
      (11 / 6) * oneLoopF2 1 √T - (∫ Y in (0 : ℝ)..1, ladderCtBracket (√T) Y) / 2 := by
  have ei : (∫ Y in (0 : ℝ)..1, lInnerIntegrand T Y) =
      ∫ Y in (0 : ℝ)..1, ((∫ x in (0 : ℝ)..1, lInR T 0 Y x) +
        11 / 6 * (Y * (Y * (1 - Y))) / massIn T Y - ladderCtBracket (√T) Y / 2) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [QED.TwoLoop.UnitVPLink.ae_ne_one] with Y hy₁ hy
    rw [uIoc_of_le zero_le_one] at hy
    have hy' : Y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, lt_of_le_of_ne hy.2 hy₁⟩
    unfold lInnerIntegrand
    congr 2
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [QED.TwoLoop.UnitVPLink.ae_ne_one] with x hx₁ hx
    rw [uIoc_of_le zero_le_one] at hx
    rw [lInR_zero ht hy' ⟨hx.1, lt_of_le_of_ne hx.2 hx₁⟩]
  have hI := (intervalIntegrable_integral_lInR (lam := 0) ht)
  have hF := ((continuousOn_div_massIn ht).intervalIntegrable (μ := volume)).const_mul (11 / 6 : ℝ)
  have hC := (intervalIntegrable_ladderCtBracket (Real.sqrt_pos.2 ht)).div_const 2
  rw [lInner, ei]
  simp_rw [mul_div_assoc (11 / 6 : ℝ)]
  rw [intervalIntegral.integral_sub (hI.add hF) hC, intervalIntegral.integral_add hI hF,
    intervalIntegral.integral_const_mul, integral_div_massIn_eq, intervalIntegral.integral_div]

private theorem ladder_slope_ct_identity {T : ℝ} (ht : 0 < T) :
    shareSlopeLim T / 4 + (∫ x in (0 : ℝ)..1, x / 4 * log ((1 - x) * T)) =
      -(∫ x in (0 : ℝ)..1, ladderCtBracket (√T) x) / 2 := by
  let M := ladderInnerMass 1 (√T)
  let L := fun x => log (M x) - log ((1 - x) * T)
  let G := fun x => x * (1 - x) * (log (M x) - log T) - x * ((1 - x) * log (1 - x))
  let C := ladderCtBracket (√T)
  let A := fun x => 2 * x * (1 + x) / (shellArg 1 x + T) +
    (1 - x) * log (1 + shellArg 1 x / T)
  let D := fun x => x * log ((1 - x) * T)
  have ht' := Real.sqrt_pos.2 ht
  have hM (x : ℝ) : M x = x ^ 2 + (1 - x) * T := by
    simp only [M, ladderInnerMass, one_pow, mul_one, Real.sq_sqrt ht.le]
  have h0 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
      shellArg 1 x + T = M x / (1 - x) := by
    rw [hM]
    simp only [shellArg, QED.TwoLoop.UnitVPLink.photonVar, one_pow, one_mul]
    field_simp [(sub_pos.mpr hx.2).ne']
  have h1 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
      log (1 + shellArg 1 x / T) = L x := by
    have hm := ladderInnerMass_pos one_pos ht' (Ioo_subset_Icc_self hx)
    have hd := sub_pos.mpr hx.2
    have e : 1 + shellArg 1 x / T = M x / ((1 - x) * T) := by
      rw [show 1 + shellArg 1 x / T = (shellArg 1 x + T) / T by field_simp [ht.ne']; ring,
        h0 hx, div_div]
    rw [e, Real.log_div hm.ne' (mul_pos hd ht).ne']
  have hI : IntervalIntegrable A volume 0 1 := by
    have hg : IntervalIntegrable
        (fun x : ℝ => 2 * x * (1 + x) * (1 - x) / M x) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
      exact (show Continuous (fun x : ℝ => 2 * x * (1 + x) * (1 - x)) by fun_prop).continuousOn.div
        (by unfold M ladderInnerMass; fun_prop)
        (fun x hx => (ladderInnerMass_pos one_pos ht' hx).ne')
    have hL : IntervalIntegrable L volume 0 1 :=
      ((QED.TwoLoop.UnitSCLimit.continuousOn_logMass ht').intervalIntegrable_of_Icc zero_le_one).sub
        (intervalIntegrable_ladder_log_prod ht)
    refine (hg.add (hL.continuousOn_mul (g := fun x : ℝ => 1 - x) (by fun_prop))).congr_ae ?_
    filter_upwards [ae_restrict_of_ae QED.TwoLoop.UnitVPLink.ae_ne_one,
      ae_restrict_mem (μ := volume) measurableSet_uIoc] with x hx₁ hx
    rw [uIoc_of_le zero_le_one] at hx
    have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, lt_of_le_of_ne hx.2 hx₁⟩
    dsimp only [A]
    rw [h0 hx', h1 hx', div_div_eq_mul_div]
  have hD : IntervalIntegrable D volume 0 1 :=
    (intervalIntegrable_ladder_log_prod ht).continuousOn_mul continuous_id.continuousOn
  have hC : IntervalIntegrable C volume 0 1 := intervalIntegrable_ladderCtBracket ht'
  have hg : ContinuousOn G (Icc 0 1) := by
    have hmul : Continuous (fun x : ℝ => (1 - x) * log (1 - x)) :=
      Real.continuous_mul_log.comp (by fun_prop)
    exact ((show Continuous (fun x : ℝ => x * (1 - x)) by fun_prop).continuousOn.mul
      ((QED.TwoLoop.UnitSCLimit.continuousOn_logMass ht').sub continuousOn_const)).sub
        (continuous_id.continuousOn.mul hmul.continuousOn)
  have hder : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt G (A x + D x + 2 * C x) x := by
    intro x hx
    have hd := sub_pos.mpr hx.2
    have hm := ladderInnerMass_pos one_pos ht' (Ioo_subset_Icc_self hx)
    have hx' := hasDerivAt_id x
    have hd' := hx'.const_sub 1
    have hM' : HasDerivAt M (2 * x - T) x := by
      rw [show M = (fun y => y ^ 2 + (1 - y) * T) from funext hM]
      convert (hasDerivAt_pow 2 x).add (hd'.mul_const T) using 1
      · rfl
      · norm_num
        ring
    have hlog := (hM'.log hm.ne').sub (hasDerivAt_const x (log T))
    have hlog' := hd'.mul (hd'.log hd.ne')
    have hh := ((hx'.mul hd').mul hlog).sub (hx'.mul hlog')
    refine hh.congr_deriv ?_
    have em : ladderInnerMass 1 (√T) x = M x := rfl
    simp only [A, D, C, ladderCtBracket, em, h0 hx, h1 hx, L, Real.log_mul hd.ne' ht.ne',
      id_eq, Pi.sub_apply, Pi.mul_apply, one_mul, neg_one_mul, sub_zero]
    change _ = 2 * x * (1 + x) / (M x / (1 - x)) +
      (1 - x) * (log (M x) - (log (1 - x) + log T)) +
        x * (log (1 - x) + log T) +
        2 * (x * (x ^ 2 + 2 * x - 2) / (2 * M x) - x / 2 * log (M x))
    have hmn : M x ≠ 0 := hm.ne'
    field_simp [hd.ne', hmn]
    have hm' : M x = x ^ 2 + (1 - x) * T := hM x
    rw [hm']
    ring
  have hz : (∫ x in (0 : ℝ)..1, A x + D x + 2 * C x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hg hder
      ((hI.add hD).add (hC.const_mul 2))]
    simp [G]
  rw [intervalIntegral.integral_add (hI.add hD) (hC.const_mul 2),
    intervalIntegral.integral_add hI hD, intervalIntegral.integral_const_mul] at hz
  have ed : (∫ x in (0 : ℝ)..1, D x) =
      4 * ∫ x in (0 : ℝ)..1, x / 4 * log ((1 - x) * T) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by unfold D; ring
  rw [ed] at hz
  change (∫ x in (0 : ℝ)..1, A x) / 4 + _ = -(∫ x in (0 : ℝ)..1, C x) / 2
  linarith only [hz]

/-- At fixed spectral mass the actual ladder and slope share converge to the Stage K ladder pair. -/
theorem tendsto_ladKer_share (P₀ : Params) (he : P₀.e ≠ 0) (hm : 0 < P₀.m)
    {T : ℝ} (hT : 4 ≤ T) :
    Tendsto (fun p : ℝ × ℝ => ladKer P₀ p.1 p.2 T +
        (oneLoopF2 P₀.m p.1 - oneLoopF2 P₀.m p.2) *
          seShellSlope (vpPhotonT P₀.m p.1 p.2 T) P₀.m / 2)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (lPair T)) := by
  have h1 : 1 ≤ T := by linarith only [hT]
  have ht := zero_lt_one.trans_le h1
  have hO := tendsto_ladderOuterLeadingCentered hm ht
  have hOl := tendsto_ladderOuterRemainder hm ht false
  have hOb := tendsto_ladderOuterRemainder hm ht true
  have hIl := tendsto_ladder_inner_leading_centered hm ht false
  have hIb := tendsto_ladder_inner_leading_centered hm ht true
  have hEl := tendsto_ladderInnerCenteredRemainder hm ht false
  have hEb := tendsto_ladderInnerCenteredRemainder hm ht true
  have hCt := (tendsto_ladder_charge_soft_centered hm).mul
    (tendsto_integral_regKernel_regulators hm ht)
  have hS := ((tendsto_oneLoopF2_diff hm).mul (tendsto_seShellSlope_centered hm hT)).div_const 2
  have h := ((((hO.add (hOl.sub hOb)).add ((hIl.sub hIb).add (hEl.sub hEb))).add hCt).add hS)
  simp only [Bool.false_eq_true, ↓reduceIte, integral_zero, sub_zero] at h
  rw [outer_ladder_model_integral ht, inner_ladder_model_integral h1] at h
  have hl : lOuter T + 9 / 8 * oneLoopF2 1 √T +
        ((∫ Y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, lInR T 0 Y x) +
          ∫ Y in (0 : ℝ)..1, Y / 4 * log ((1 - Y) * T)) +
        17 / 24 * oneLoopF2 1 √T + (1 / 2) * shareSlopeLim T / 2 = lPair T := by
    rw [lPair, ladder_inner_stage_value ht]
    linarith only [ladder_slope_ct_identity ht]
  rw [hl] at h
  refine h.congr' ?_
  filter_upwards [eventually_xExact_mass_separation hm hT, eventually_regRange hm P₀.m]
    with p hp hp'
  have hpT : (p.1 / P₀.m) ^ 2 ≠ T := by linarith only [hp.2.2.1, ht]
  have hqT : (p.2 / P₀.m) ^ 2 ≠ T := by linarith only [hp.2.2.2, ht]
  have eO := uBDT_ladder_outer_eq_centered P₀ he hm hp.1 hp.2.1 h1
    ((div_le_one hm).2 hp'.2.1.le) ((one_le_div hm).2 hp'.2.2.le) hpT hqT
  have eI := uBDT_ladder_inner_eq_centered P₀ he hm hp.1 hp.2.1 h1 hpT hqT
  have eC := normalized_cbVPKer_eq_ladderDeltaOne he hm hp.1 hp.2.1 ht hpT hqT
  have eF := oneLoopF2_eq_one_div (μ := p.1) hm
  have eG := oneLoopF2_eq_one_div (μ := p.2) hm
  have eTail := photonTail_vpPhotonT_scale_zero hm hp.1 (hp.1.trans hp.2.1) ht
  dsimp only at eO eI
  simp only [ladKer, kerNorm, mul_add, Complex.add_re, eF, eG, eTail]
  rw [← eO, eC]
  linarith only [eI]

end QED.ChainProof.SetCRegDisp
