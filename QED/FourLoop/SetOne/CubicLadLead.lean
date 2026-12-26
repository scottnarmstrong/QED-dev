/-
Portions adapted for two insertions from QED/ChainProof/
SetCRegBndLadderLim.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicLadStages
public import QED.ChainProof.SetCRegBndLadderLim
import all QED.ChainProof.SetCRegBndLadderLim
import all QED.FourLoop.SetOne.CubicTail
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Taking the limit of the leading inner term
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)
open QED.TwoLoop.UnitLLink
open QED.ChainProof.SetCUnitM (ladderDressedRadial)
open QED.TwoLoop.VPUnit
private theorem ladderInnerLeading_center_eq {mγ Λ T la : ℝ}
    (hmγ : 0 < mγ) (hreg : mγ ≤ Λ) (hT : 0 < T) :
    let R := line3 1 mγ Λ T
    ladderInnerLeading R la - oneLoopF2 1 la / 4 * photonTail R 0 =
      ∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1,
        ladderLeadingWeight la Y x * (photonTail R (ladderLeadingShift la Y x) -
          photonTail R 0) := by
  let R := line3 1 mγ Λ T
  let q := photonTail R 0
  let w : ℝ → ℝ → ℝ := ladderLeadingWeight la
  let f : ℝ → ℝ → ℝ := fun Y x => w Y x * photonTail R (ladderLeadingShift la Y x)
  let g : ℝ → ℝ → ℝ := fun Y x => w Y x * q
  let B := photonK mγ Λ / T * π
  have hΛ : 0 < Λ := hmγ.trans_le hreg
  have hq0 : 0 ≤ q := tail3_nonneg hmγ hΛ hT one_pos le_rfl
  have hqB : q ≤ B := by
    simpa only [one_pow, mul_one] using tail3_le hmγ hΛ hT one_pos (a := 0) le_rfl
  have hw := measurable_ladderLeadingWeight la
  have hf : Measurable fun p : ℝ × ℝ => f p.1 p.2 := hw.mul (measurable_ladderLeadingTail mγ Λ T la)
  have hg : Measurable fun p : ℝ × ℝ => g p.1 p.2 := hw.mul measurable_const
  have hfB {Y x : ℝ} (hY : Y ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
      ‖f Y x‖ ≤ B / 2 := by
    have ⟨hw0, hw1⟩ := ladderLeadingWeight_bounds la hY hx
    have hA := ladderLeadingShift_nonneg la hY hx
    have h0 := tail3_nonneg hmγ hΛ hT one_pos hA
    have hB : photonTail R (ladderLeadingShift la Y x) ≤ B := by
      simpa only [one_pow, mul_one] using tail3_le hmγ hΛ hT one_pos hA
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

private theorem leading_heavy_node {m T Y x : ℝ} (hm : 0 < m) (hT : 0 < T)
    (hy : Y ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun p : ℝ × ℝ =>
      let R := line3 1 (p.1 / m) (p.2 / m) T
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

theorem tendsto_ladder_inner_leading_centered {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    (heavy : Bool) :
    Tendsto (fun p : ℝ × ℝ =>
      let R := line3 1 (p.1 / m) (p.2 / m) T
      let la := if heavy then p.2 / m else p.1 / m
      ladderInnerLeading R la - oneLoopF2 1 la / 4 * photonTail R 0)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1,
        if heavy then 0 else
        -(ladderLeadingWeight 0 Y x * log (1 + ladderLeadingShift 0 Y x / T)))) := by
  let F := fun (p : ℝ × ℝ) Y x =>
    let R := line3 1 (p.1 / m) (p.2 / m) T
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
        have h := tendsto_tail3_diff_moving hm hT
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

end
end QED.ChainPilot.Cubic
end
