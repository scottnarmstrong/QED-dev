/-
Portions adapted for two insertions from QED/ChainProof/
SetCRegBndLadderLimIn.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicLadStages
public import QED.ChainProof.SetCRegBndLadderLimIn
import all QED.ChainProof.SetCRegBndLadderLimIn
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The centered inner endpoint in the regulator limit
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)
open QED.TwoLoop.UnitLLink QED.TwoLoop.VPUnit QED.TwoLoop.UnitSCLimit
private theorem ladderInner_radial_limit {m T Y x : ℝ} (hm : 0 < m) (hT : 0 < T)
    (hy : Y ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) (heavy : Bool) :
    Tendsto (fun p : ℝ × ℝ => ∫ z in Ioi (0 : ℝ),
      ladderInnerRadialRemainder (p.1 / m) (p.2 / m) T (if heavy then p.2 / m else p.1 / m) Y x z)
      (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (∫ z in Ioi (0 : ℝ), if heavy then 0 else ladderInnerLimitResidual T Y x z)) := by
  let d := 1 - Y
  let c := Y * d
  let P := Y * x * (1 - x) / 2
  let Q := x * (3 * Y - 2) + (1 - x) * (4 * Y - Y ^ 2 - 2) - 2 * c * (1 - x) ^ 2 / x
  let r := fun z => c / (z + c)
  let h := fun la => ladderInnerMass 1 la x / x
  let s := fun la z => (Y ^ 2 + (z + c) * h la) / d
  let M := fun p : ℝ × ℝ => if heavy then p.2 / m else p.1 / m
  have hd : 0 < d := sub_pos.mpr hy.2
  have hc : 0 < c := mul_pos hy.1 hd
  let K := |P / d| * (17 * c * d / x) + |P / d ^ 2| * |Q| * (3 * d ^ 2 / x ^ 2)
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun z => K / (z + c) ^ 2) (Eventually.of_forall fun p => ?_) ?_
    (integrableOn_ladder_inv_square hc K) ?_
  · have hR : Measurable (line3 1 (p.1 / m) (p.2 / m) T) := by
      unfold line3
      fun_prop
    have hh := measurable_deriv (line3 1 (p.1 / m) (p.2 / m) T)
    exact (show Measurable (fun z =>
      ladderInnerRadialRemainder (p.1 / m) (p.2 / m) T (M p) Y x z) from by
      unfold ladderInnerRadialRemainder
      dsimp only
      fun_prop).aestronglyMeasurable
  · filter_upwards [eventually_regRange one_pos 1] with p hp
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    let a := p.1 / m
    let b := p.2 / m
    let R := line3 1 a b T
    let S := s (M p) z
    have ha := div_pos hp.1 hm
    have hab := div_le_div_of_nonneg_right (hp.2.1.le.trans hp.2.2.le) hm.le
    have hzc : 0 < z + c := add_pos hz hc
    have hS : (z + c) * x / d ≤ S := div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (ladder_h_nonneg (M p) hx) hzc.le).trans
        (le_add_of_nonneg_left (sq_nonneg Y))) hd.le
    have hl := div_pos (mul_pos hzc hx.1) hd
    have hs : 0 < S := hl.trans_le hS
    have hr : 0 ≤ r z := div_nonneg hc.le hzc.le
    have hr1 : r z ≤ 1 := (div_le_one hzc).2 (le_add_of_nonneg_left hz.le)
    have hR : 0 ≤ R S := line3_nonneg ha (ha.trans_le hab) hT one_pos hs.le
    have hB := line3_le_single one_pos ha hab hT hs.le
    rw [one_pow, mul_one] at hB
    have hR' : R S ≤ d / ((z + c) * x) := by
      refine hB.trans ((one_div_le_one_div_of_le hl
        (hS.trans (le_add_of_nonneg_right hT.le))).trans_eq ?_)
      rw [one_div_div]
    have hD := mul_abs_deriv_line3_le one_pos ha hab hT hs
    rw [one_pow, mul_one] at hD
    have hD' : |deriv R S| ≤ 3 * d ^ 2 / ((z + c) * x) ^ 2 := by
      calc
        _ ≤ (3 / (S + T)) / S :=
          (le_div_iff₀ hs).2 (by simpa only [mul_comm] using hD)
        _ ≤ (3 / ((z + c) * x / d)) / ((z + c) * x / d) := by
          refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num)
            hl (hS.trans (le_add_of_nonneg_right hT.le))) hs.le).trans ?_
          exact div_le_div_of_nonneg_left (by positivity) hl hS
        _ = _ := by field_simp [hd.ne', hzc.ne', hx.1.ne']
    have hr8 : |8 * r z - 9 * r z ^ 2| ≤ 17 * r z := by
      have h := mul_le_of_le_one_left hr hr1
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      nlinarith only [h]
    have hr0 : |1 - r z| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hr1)]; linarith only [hr]
    change ‖P / d * (8 * r z - 9 * r z ^ 2) * R S -
      P / d ^ 2 * (Q * (1 - r z)) * deriv R S‖ ≤ _
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    simp only [abs_mul, abs_of_nonneg hR]
    have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left hr8 (abs_nonneg (P / d))) hR' hR
      (mul_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) hr))
    have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hr0 (abs_nonneg Q)) (abs_nonneg (P / d ^ 2)))
      hD' (abs_nonneg _) (by positivity)
    refine (add_le_add h₁ h₂).trans_eq ?_
    dsimp only [r, K]
    field_simp [hzc.ne', hx.1.ne']
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hzc : 0 < z + c := add_pos hz hc
    have hs0 : 0 < s 0 z := by
      dsimp only [s, h]
      have h0 := hx.1.trans_le (ladder_h_nonneg 0 hx)
      positivity
    cases heavy
    · have hM : Tendsto M (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
        have hh : Tendsto (fun p : ℝ × ℝ => p.1) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) :=
          tendsto_fst.mono_right nhdsWithin_le_nhds
        simpa only [M, Bool.false_eq_true, ↓reduceIte, zero_div] using hh.div_const m
      have hs' : Continuous (fun la => s la z) := by unfold s h ladderInnerMass; fun_prop
      have hS := (hs'.tendsto 0).comp hM
      have hR := tendsto_line3_regulators hm hT hs0 hS
      have hD := tendsto_deriv_line3_regulators hm hT hs0 hS
      have e : s 0 z = (Y ^ 2 + (z + c) * x) / d := by
        simp only [s, h, ladderInnerMass, mul_one, mul_zero, add_zero, pow_two,
          mul_div_cancel_right₀ _ hx.1.ne']
      rw [e] at hR hD
      simpa only [↓reduceIte, Bool.false_eq_true, ladderInnerLimitResidual,
        ladderInnerRadialRemainder, Function.comp_def, neg_div, one_div, d, c, P, Q, r, s, h, M]
        using (hR.const_mul (P / d * (8 * r z - 9 * r z ^ 2))).sub
          (hD.const_mul (P / d ^ 2 * (Q * (1 - r z))))
    · have hM : Tendsto M (𝓝[>] 0 ×ˢ atTop) atTop := by
        exact (tendsto_div_const_atTop_of_pos hm).2 tendsto_snd
      have hh : Tendsto h atTop atTop := by
        have h1 := (tendsto_pow_atTop (n := 2) two_ne_zero).const_mul_atTop
          (sub_pos.mpr hx.2)
        have h2 := tendsto_atTop_add_const_left _ (x ^ 2) h1
        exact (tendsto_div_const_atTop_of_pos hx.1).2 (by
          simpa only [ladderInnerMass, one_pow, mul_one] using h2)
      have hS : Tendsto (fun p => s (M p) z) (𝓝[>] 0 ×ˢ atTop) atTop :=
        (tendsto_div_const_atTop_of_pos hd).2
          (tendsto_atTop_add_const_left _ (Y ^ 2) ((hh.comp hM).const_mul_atTop hzc))
      obtain ⟨hR, hD⟩ := tendsto_line3_and_deriv_atTop hm hT hS
      simpa only [↓reduceIte, ladderInnerRadialRemainder, Function.comp_def,
        mul_zero, sub_zero, d, c, P, Q, r, s, h, M] using
        (hR.const_mul (P / d * (8 * r z - 9 * r z ^ 2))).sub
          (hD.const_mul (P / d ^ 2 * (Q * (1 - r z))))

/-- The inner centered remainder converges for the light ordinary photon and vanishes
for the heavy ordinary photon. -/
theorem tendsto_ladderInnerCenteredRemainder {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    (heavy : Bool) :
    Tendsto (fun p : ℝ × ℝ => ∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1,
      ladderInnerCenteredRemainder (p.1 / m) (p.2 / m) T (if heavy then p.2 / m else p.1 / m) Y x)
      (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1,
        if heavy then 0 else ladderInnerLimitCentered T Y x)) := by
  let G := fun Y : ℝ => 17 / (2 * √T) + (6 / √T) * (1 - Y) ^ (-(1 / 2) : ℝ) +
    3 / T * (1 - Real.log (1 - Y))
  let E := fun x : ℝ => (3 / T) * (-Real.log x)
  have hlog : IntervalIntegrable Real.log volume 0 1 := intervalIntegral.intervalIntegrable_log'
  have hlog' : IntervalIntegrable (fun Y : ℝ => Real.log (1 - Y)) volume 0 1 := by
    simpa only [sub_self, sub_zero] using hlog.symm.comp_sub_left (1 : ℝ)
  have hpow : IntervalIntegrable (fun Y : ℝ => (1 - Y) ^ (-(1 / 2) : ℝ)) volume 0 1 := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (r := -(1 / 2 : ℝ)) (by norm_num)).symm.comp_sub_left 1
    rwa [sub_self, sub_zero] at h
  have hG : IntegrableOn G (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      ((intervalIntegrable_const.add (hpow.const_mul _)).add
        ((intervalIntegrable_const.sub hlog').const_mul _))
  have hE : IntegrableOn E (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 (hlog.neg.const_mul _)
  refine tendsto_setC_iterated_unit_integral hG hE (Eventually.of_forall fun p => ?_) ?_ ?_
  · let a := p.1 / m
    let b := p.2 / m
    let la := if heavy then b else a
    have hR : Measurable (line3 1 a b T) := by
      unfold line3
      fun_prop
    have hD := measurable_deriv (line3 1 a b T)
    have hRad : Measurable (fun u : (ℝ × ℝ) × ℝ =>
        ladderInnerRadialRemainder a b T la u.1.1 u.1.2 u.2) := by
      unfold ladderInnerRadialRemainder ladderInnerMass
      dsimp only
      fun_prop
    have hShell : Measurable (fun u : ℝ × ℝ =>
        u.1 ^ 2 * (1 - u.2) ^ 3 / (ladderInnerMass 1 la u.2 / u.2) *
          line3 1 a b T (shellArg 1 u.1)) := by
      unfold ladderInnerMass shellArg QED.TwoLoop.UnitVPLink.photonVar
      fun_prop
    exact (hRad.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioi 0))).measurable.add hShell
  · filter_upwards [eventually_regRange one_pos 1] with p hp
    intro Y hy x hx
    let la := if heavy then p.2 / m else p.1 / m
    have ha := div_pos hp.1 hm
    have hab := div_le_div_of_nonneg_right (hp.2.1.le.trans hp.2.2.le) hm.le
    have hd := sub_pos.mpr hy.2
    have hc : Y * (1 - Y) ≤ 1 :=
      (mul_le_of_le_one_left hd.le hy.2.le).trans (sub_le_self 1 hy.1.le)
    have hn : 0 ≤ -log x - log (1 - Y) := by
      exact add_nonneg (neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le))
        (neg_nonneg.mpr (Real.log_nonpos hd.le (sub_le_self 1 hy.1.le)))
    rw [Real.norm_eq_abs]
    refine (abs_integral_ladderInnerRadialRemainder_add_shell_le la ha hab hT hy hx).2.trans ?_
    dsimp only [G, E]
    rw [Real.rpow_neg hd.le, ← Real.sqrt_eq_rpow]
    have hb := mul_le_mul_of_nonneg_right hc hn
    have hh := mul_le_mul_of_nonneg_left (add_le_add_right hb 1)
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 3) hT.le)
    calc
      _ ≤ 17 / (2 * √T) + 6 / (√(1 - Y) * √T) +
          3 / T * (1 + 1 * (-log x - log (1 - Y))) := add_le_add_right hh _
      _ = _ := by ring
  · intro Y hy x hx
    have hRad := ladderInner_radial_limit hm hT hy hx heavy
    have hyS : 0 < shellArg 1 Y := by
      simp only [shellArg, QED.TwoLoop.UnitVPLink.photonVar, one_pow, one_mul]
      exact div_pos (sq_pos_of_pos hy.1) (sub_pos.mpr hy.2)
    have hPhoton := tendsto_line3_regulators hm hT hyS tendsto_const_nhds
    let H := fun la => ladderInnerMass 1 la x / x
    cases heavy
    · have hM : Tendsto (fun p : ℝ × ℝ => p.1 / m) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
        have h : Tendsto (fun p : ℝ × ℝ => p.1) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) :=
          tendsto_fst.mono_right nhdsWithin_le_nhds
        simpa only [zero_div] using h.div_const m
      have hh : Continuous H := by unfold H ladderInnerMass; fun_prop
      have he : H 0 = x := by simp [H, ladderInnerMass, pow_two, hx.1.ne']
      have h := (hh.tendsto 0).comp hM
      rw [he] at h
      have hsoft := ((tendsto_const_nhds (x := Y ^ 2 * (1 - x) ^ 3)).div h hx.1.ne').mul
        hPhoton
      simpa only [ladderInnerCenteredRemainder, ladderInnerLimitCentered, H,
        Bool.false_eq_true, ↓reduceIte, mul_one_div, Function.comp_def, Pi.div_apply]
        using hRad.add hsoft
    · have hM : Tendsto (fun p : ℝ × ℝ => p.2 / m) (𝓝[>] 0 ×ˢ atTop) atTop :=
        (tendsto_div_const_atTop_of_pos hm).2 tendsto_snd
      have hh : Tendsto H atTop atTop := by
        have h := (tendsto_pow_atTop (n := 2) two_ne_zero).const_mul_atTop (sub_pos.mpr hx.2)
        exact (tendsto_div_const_atTop_of_pos hx.1).2 (by
          simpa only [H, ladderInnerMass, one_pow, mul_one] using
            tendsto_atTop_add_const_left _ (x ^ 2) h)
      have hsoft := ((tendsto_const_nhds (x := Y ^ 2 * (1 - x) ^ 3)).div_atTop
        (hh.comp hM)).mul hPhoton
      simpa only [ladderInnerCenteredRemainder, H, ↓reduceIte, Function.comp_def,
        integral_zero, zero_mul, add_zero] using hRad.add hsoft

end
end QED.ChainPilot.Cubic
end
