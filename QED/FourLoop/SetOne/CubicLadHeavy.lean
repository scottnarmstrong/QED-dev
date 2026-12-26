/-
Portions adapted for two insertions from QED/ChainProof/
SetCRegBndLadderLimOut.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicLadStages
public import QED.FourLoop.SetOne.CubicLadLog
public import QED.FourLoop.SetOne.CubicLadOuter
public import QED.ChainProof.SetCRegBndLadderLimOut
import all QED.ChainProof.SetCRegBndLadderLimOut
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removing the photon regulators on the outer ladder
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

private theorem tendsto_outer_remainder_slice {m T Y x : ℝ} (hm : 0 < m) (hT : 0 < T)
    (hy : Y ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) (heavy : Bool) :
    Tendsto (fun p : ℝ × ℝ => ∫ w in Ioi (Y * (1 - Y)),
      ladderOuterRemainder (line3 1 (p.1 / m) (p.2 / m) T)
        (if heavy then p.2 / m else p.1 / m) Y x w)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (∫ w in Ioi (Y * (1 - Y)),
        if heavy then 0 else ladderOuterLimitResidual T Y x w)) := by
  let c := Y * (1 - Y)
  let d := 1 - x
  let Q := x * (3 * Y - 2) + (1 - x) * (4 * Y - Y ^ 2 - 2) - 2 * c * (1 - x) ^ 2 / x
  let s := shellArg 1 x
  let A := Y * x ^ 2 / 2
  let B := Y * x ^ 3 / (2 * d)
  let K := |A| * (17 * c / T) + |B| * |Q| * (3 / (s * T))
  let M := fun p : ℝ × ℝ => if heavy then p.2 / m else p.1 / m
  have hc : 0 < c := mul_pos hy.1 (sub_pos.mpr hy.2)
  have hs : 0 < s := outer_shell_pos hx
  have hK : IntegrableOn (fun w : ℝ => K / w ^ 2) (Ioi c) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hc).const_mul K).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg (hc.trans hw).le,
      Real.rpow_two, div_eq_mul_inv]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun w => K / w ^ 2) (Eventually.of_forall fun p => ?_) ?_ hK ?_
  · have hR : Measurable (line3 1 (p.1 / m) (p.2 / m) T) := by
      unfold line3
      fun_prop
    have hD := measurable_deriv (line3 1 (p.1 / m) (p.2 / m) T)
    exact (show Measurable (fun w =>
      ladderOuterRemainder (line3 1 (p.1 / m) (p.2 / m) T) (M p) Y x w) from by
      unfold ladderOuterRemainder
      dsimp only
      fun_prop).aestronglyMeasurable
  · filter_upwards [eventually_regRange one_pos 1] with p hp
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    have hw₀ := hc.trans hw
    let R := line3 1 (p.1 / m) (p.2 / m) T
    let S := s + ladderOuterShift (M p) Y x / w
    let r := c / w
    have hS : s ≤ S := le_add_of_nonneg_right
      (div_nonneg (outer_shift_nonneg _ hy hx) hw₀.le)
    have hSp : 0 < S := hs.trans_le hS
    have ha := div_pos hp.1 hm
    have hab := div_le_div_of_nonneg_right (hp.2.1.le.trans hp.2.2.le) hm.le
    have hR0 : 0 ≤ R S := line3_nonneg ha (ha.trans_le hab) hT one_pos hSp.le
    have hRg := line3_le_single one_pos ha hab hT hSp.le
    rw [one_pow, mul_one] at hRg
    have hRb : R S ≤ 1 / T :=
      hRg.trans (one_div_le_one_div_of_le hT (le_add_of_nonneg_left hSp.le))
    have hDb := mul_abs_deriv_line3_le one_pos ha hab hT hSp
    rw [one_pow, mul_one] at hDb
    have hD : |deriv R S| ≤ 3 / (s * T) := by
      rw [← div_div]
      calc
        _ ≤ (3 / (S + T)) / S :=
          (le_div_iff₀ hSp).2 (by simpa only [mul_comm] using hDb)
        _ ≤ (3 / T) / s := by
          refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hT
            (le_add_of_nonneg_left hSp.le)) hSp.le).trans ?_
          exact div_le_div_of_nonneg_left (by positivity) hs hS
        _ = _ := by ring
    have hr : 0 ≤ r := div_nonneg hc.le hw₀.le
    have hr1 : r ≤ 1 := (div_le_one hw₀).2 hw.le
    have hr2 : |8 * r - 9 * r ^ 2| ≤ 17 * r := by
      have hh := mul_le_of_le_one_left hr hr1
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      nlinarith only [hh]
    have hr0 : |1 - r| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hr1)]; linarith only [hr]
    have e : ladderOuterRemainder R (M p) Y x w =
        A / w * (8 * r - 9 * r ^ 2) * R S -
          B / w ^ 2 * (Q * (1 - r)) * deriv R S := by
      simp only [ladderOuterRemainder, A, B, d, Q, r, S, c, s, div_div]
    rw [Real.norm_eq_abs, e]
    refine (abs_sub _ _).trans ?_
    simp only [abs_mul, abs_div, abs_of_nonneg hw₀.le, abs_of_nonneg (sq_nonneg w),
      abs_of_nonneg hR0]
    have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left hr2 (div_nonneg (abs_nonneg A) hw₀.le))
      hRb hR0 (by positivity)
    have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hr0 (abs_nonneg Q)) (div_nonneg (abs_nonneg B) (sq_nonneg w)))
      hD (abs_nonneg _) (by positivity)
    refine (add_le_add h₁ h₂).trans_eq ?_
    dsimp only [r, K]
    field_simp [hw₀.ne', hT.ne', hs.ne']
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    have hw₀ := hc.trans hw
    let S := fun la => s + ladderOuterShift la Y x / w
    have he (R : ℝ → ℝ) (la : ℝ) : ladderOuterRemainder R la Y x w =
        A / w * (8 * (c / w) - 9 * (c / w) ^ 2) * R (S la) -
          B / w ^ 2 * (Q * (1 - c / w)) * deriv R (S la) := by
      simp only [ladderOuterRemainder, A, B, d, Q, S, c, s, div_div]
    simp_rw [he]
    cases heavy
    · have hS' : Continuous S := by unfold S ladderOuterShift; fun_prop
      have hS := (hS'.tendsto 0).comp (outer_mass_small (m := m))
      have hS₀ : 0 < S 0 := add_pos_of_pos_of_nonneg hs
        (div_nonneg (outer_shift_nonneg _ hy hx) hw₀.le)
      have hR := tendsto_line3_regulators hm hT hS₀ hS
      have hD := tendsto_deriv_line3_regulators hm hT hS₀ hS
      have hh := (hR.const_mul (A / w * (8 * (c / w) - 9 * (c / w) ^ 2))).sub
        (hD.const_mul (B / w ^ 2 * (Q * (1 - c / w))))
      simpa only [Function.comp_def, Bool.false_eq_true, ↓reduceIte, ladderOuterLimitResidual,
        A, B, d, Q, S, c, s, div_div, neg_div, M] using hh
    · have hM : Tendsto (fun p : ℝ × ℝ => p.2 / m) (𝓝[>] 0 ×ˢ atTop) atTop :=
        (tendsto_div_const_atTop_of_pos hm).2 tendsto_snd
      have hS : Tendsto (fun p : ℝ × ℝ => S (p.2 / m)) (𝓝[>] 0 ×ˢ atTop) atTop :=
        tendsto_atTop_add_const_left _ s
          ((tendsto_div_const_atTop_of_pos hw₀).2 ((outer_shift_atTop hy hx).comp hM))
      obtain ⟨hR, hD⟩ := tendsto_line3_and_deriv_atTop hm hT hS
      simpa only [↓reduceIte, mul_zero, sub_zero] using
        (hR.const_mul (A / w * (8 * (c / w) - 9 * (c / w) ^ 2))).sub
          (hD.const_mul (B / w ^ 2 * (Q * (1 - c / w))))

/-- The regular outer integral converges for the light mass and vanishes for the heavy mass. -/
theorem tendsto_ladderOuterRemainder {m T : ℝ} (hm : 0 < m) (hT : 0 < T) (heavy : Bool) :
    Tendsto (fun p : ℝ × ℝ => ∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1,
      ∫ w in Ioi (Y * (1 - Y)), ladderOuterRemainder (line3 1 (p.1 / m) (p.2 / m) T)
        (if heavy then p.2 / m else p.1 / m) Y x w)
      (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, ∫ w in Ioi (Y * (1 - Y)),
        if heavy then 0 else ladderOuterLimitResidual T Y x w)) := by
  let G := fun Y : ℝ => (17 + 16 * (Y ^ (-(1 / 2) : ℝ) + (1 - Y) ^ (-(1 / 2) : ℝ))) / T
  have h₀ := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
    (r := -(1 / 2)) (by norm_num)
  have h₁ : IntervalIntegrable (fun Y : ℝ => (1 - Y) ^ (-(1 / 2) : ℝ)) volume 0 1 := by
    simpa only [sub_self, sub_zero] using h₀.symm.comp_sub_left 1
  have hG : IntegrableOn G (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      ((intervalIntegrable_const.add ((h₀.add h₁).const_mul 16)).div_const T)
  refine tendsto_setC_iterated_unit_integral hG (integrableOn_const (C := (0 : ℝ)) (by simp))
    (Eventually.of_forall fun p => ?_) ?_ (fun Y hy x hx =>
      tendsto_outer_remainder_slice hm hT hy hx heavy)
  · let a := p.1 / m
    let b := p.2 / m
    let la := if heavy then b else a
    have hR : Measurable (line3 1 a b T) :=
      (measurable_line3 1 a b).comp (measurable_const.prodMk measurable_id)
    have hD := measurable_deriv (line3 1 a b T)
    have hRad : Measurable (fun u : (ℝ × ℝ) × ℝ =>
        ladderOuterRemainder (line3 1 a b T) la u.1.1 u.1.2
          (u.1.1 * (1 - u.1.1) + u.2)) := by
      unfold ladderOuterRemainder ladderOuterShift shellArg QED.TwoLoop.UnitVPLink.photonVar
      dsimp only
      fun_prop
    change Measurable (fun u : ℝ × ℝ => ∫ w in Ioi (u.1 * (1 - u.1)),
      ladderOuterRemainder (line3 1 a b T) la u.1 u.2 w)
    simp_rw [← photonTail_eq_Ioi]
    exact (hRad.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioi 0))).measurable
  · filter_upwards [eventually_regRange one_pos 1] with p hp
    intro Y hy x hx
    let la := if heavy then p.2 / m else p.1 / m
    have ha := div_pos hp.1 hm
    have hab := div_le_div_of_nonneg_right (hp.2.1.le.trans hp.2.2.le) hm.le
    have hd := sub_pos.mpr hy.2
    have hY := Real.sqrt_pos.2 hy.1
    have hd' := Real.sqrt_pos.2 hd
    have hS : 1 ≤ √Y + √(1 - Y) := by
      refine le_of_sq_le_sq ?_ (add_nonneg hY.le hd'.le)
      nlinarith only [Real.sq_sqrt hy.1.le, Real.sq_sqrt hd.le, mul_nonneg hY.le hd'.le]
    rw [Real.norm_eq_abs, add_zero]
    refine (abs_integral_ladderOuterRemainder_le la ha hab hT hy hx).2.trans ?_
    unfold G
    rw [Real.rpow_neg hy.1.le, Real.rpow_neg hd.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul hy.1.le]
    have hh : 1 / (√Y * √(1 - Y)) ≤ (√Y)⁻¹ + (√(1 - Y))⁻¹ := by
      calc
        _ ≤ (√Y + √(1 - Y)) / (√Y * √(1 - Y)) :=
          div_le_div_of_nonneg_right hS (by positivity)
        _ = _ := by field_simp [hY.ne', hd'.ne']; ring
    rw [← mul_one_div 16]
    exact div_le_div_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_left hh (by norm_num)) 17) hT.le


private theorem outer_ladder_tail_limit {m T s k : ℝ} (hm : 0 < m)
    (hT : 0 < T) (hs : 0 < s) (hk : 0 < k)
    {lo hi : ℝ × ℝ → ℝ} (hlo : Tendsto lo (𝓝[>] 0 ×ˢ atTop) (𝓝 k))
    (hhi : Tendsto hi (𝓝[>] 0 ×ˢ atTop) atTop)
    (hb : ∀ᶠ p in 𝓝[>] 0 ×ˢ atTop, k ≤ lo p ∧ lo p ≤ hi p) :
    Tendsto (fun p : ℝ × ℝ => ∫ u in lo p..hi p,
      line3 1 (p.1 / m) (p.2 / m) T (s + u) / u)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (log (1 + (s + T) / k) / (s + T))) := by
  let R := fun p : ℝ × ℝ => line3 1 (p.1 / m) (p.2 / m) T
  let f := fun p : ℝ × ℝ => (Ioc (lo p) (hi p)).indicator (fun u => R p (s + u) / u)
  have eL : (∫ u in Ioi k, 1 / (u * (s + T + u))) = log (1 + (s + T) / k) / (s + T) := by
    have h := (hasIoiInt_master2 (add_pos hs hT) (c := k) one_pos hk).2
    rw [← photonTail_eq_Ioi, photonTail]
    simpa only [masterK2, mul_one, add_comm k] using h
  rw [← eL]
  have hD : IntegrableOn (fun u : ℝ => 1 / u ^ 2) (Ioi k) := by
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hk).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg (hk.trans hu).le,
      Real.rpow_two, one_div]
  have h : Tendsto (fun p => ∫ u in Ioi k, f p u)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (∫ u in Ioi k, 1 / (u * (s + T + u)))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (F := f) (f := fun u => 1 / (u * (s + T + u))) (μ := volume.restrict (Ioi k))
      (fun u => 1 / u ^ 2) (Eventually.of_forall fun p => ?_) ?_ hD ?_
    · have hR : Measurable (R p) := by unfold R line3; fun_prop
      exact ((show Measurable (fun u => R p (s + u) / u) by
        fun_prop).indicator measurableSet_Ioc).aestronglyMeasurable
    · filter_upwards [eventually_regRange one_pos 1] with p hp
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu₀ := hk.trans hu
      have ha := div_pos hp.1 hm
      have hab := div_le_div_of_nonneg_right (hp.2.1.le.trans hp.2.2.le) hm.le
      have hx := (add_pos hs hu₀).le
      have hh := line3_le_single one_pos ha hab hT hx
      rw [one_pow, mul_one] at hh
      by_cases hmem : u ∈ Ioc (lo p) (hi p)
      · dsimp only [f]
        rw [indicator_of_mem hmem, Real.norm_of_nonneg (div_nonneg
          (line3_nonneg ha (ha.trans_le hab) hT one_pos hx) hu₀.le)]
        calc
          _ ≤ (1 / (s + u + T)) / u := div_le_div_of_nonneg_right hh hu₀.le
          _ ≤ (1 / u) / u := by
            refine div_le_div_of_nonneg_right (one_div_le_one_div_of_le hu₀ ?_) hu₀.le
            linarith only [hs, hT]
          _ = _ := by rw [div_div, pow_two]
      · dsimp only [f]
        rw [indicator_of_notMem hmem, norm_zero]
        positivity
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu₀ : 0 < u := hk.trans hu
      have hh := (tendsto_line3_regulators hm hT (add_pos hs hu₀)
        tendsto_const_nhds).div_const u
      have h' : (1 / (s + u + T)) / u = 1 / (u * (s + T + u)) := by
        rw [div_div]
        ring
      rw [h'] at hh
      refine hh.congr' ?_
      filter_upwards [hlo (Iio_mem_nhds hu), hhi (Ici_mem_atTop u)] with p hp hq
      exact (indicator_of_mem (show u ∈ Ioc (lo p) (hi p) from ⟨hp, hq⟩) _).symm
  refine h.congr' ?_
  filter_upwards [hb] with p hp
  dsimp only [f]
  rw [intervalIntegral.integral_of_le hp.2, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr]
  exact fun _ hx => hp.1.trans_lt hx.1

private theorem tendsto_outer_leading_slice {m T Y x : ℝ} (hm : 0 < m) (hT : 0 < T)
    (hy : Y ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun p : ℝ × ℝ => ladderOuterLeadingCentered (p.1 / m) (p.2 / m) T Y x)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (ladderOuterLimitLeading T Y x)) := by
  let c := Y * (1 - Y)
  let s := shellArg 1 x
  let g := fun la => ladderOuterShift la Y x
  let R := fun p : ℝ × ℝ => line3 1 (p.1 / m) (p.2 / m) T
  let W := Y * x ^ 2 / 2
  have hd := sub_pos.mpr hy.2
  have hd' := sub_pos.mpr hx.2
  have hc : 0 < c := mul_pos hy.1 hd
  have hs : 0 < s := outer_shell_pos hx
  have hg (la : ℝ) : 0 < g la :=
    div_pos (mul_pos hx.1 (add_pos_of_pos_of_nonneg (sq_pos_of_pos hy.1)
      (mul_nonneg hd.le (sq_nonneg _)))) hd'
  have hg₀ : Continuous g := by unfold g ladderOuterShift; fun_prop
  have hlow := ((hg₀.tendsto 0).comp (outer_mass_small (m := m))).div_const c
  have hb : Tendsto (fun p : ℝ × ℝ => p.2 / m) (𝓝[>] 0 ×ˢ atTop) atTop :=
    (tendsto_div_const_atTop_of_pos hm).2 tendsto_snd
  have hhigh := (tendsto_div_const_atTop_of_pos hc).2 ((outer_shift_atTop hy hx).comp hb)
  have horder {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : g a ≤ g b := by
    apply div_le_div_of_nonneg_right _ hd'.le
    exact mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab 2) hd.le) _) hx.1.le
  have htail := outer_ladder_tail_limit hm hT hs (div_pos (hg 0) hc)
    hlow hhigh (by
      filter_upwards [eventually_regRange one_pos 1] with p hp
      have ha := div_pos hp.1 hm
      have hab := div_le_div_of_nonneg_right (hp.2.1.le.trans hp.2.2.le) hm.le
      exact ⟨div_le_div_of_nonneg_right (horder le_rfl ha.le) hc.le,
        div_le_div_of_nonneg_right (horder ha.le hab) hc.le⟩)
  let N := fun p : ℝ × ℝ => 1 - Y + Y ^ 2 / (p.2 / m) ^ 2
  let D := fun p : ℝ × ℝ => Y ^ 2 + (1 - Y) * (p.1 / m) ^ 2
  have hN : Tendsto N (𝓝[>] 0 ×ˢ atTop) (𝓝 (1 - Y)) := by
    simpa only [N, Function.comp_def, add_zero] using
      ((tendsto_const_div_sq (Y ^ 2)).comp hb).const_add (1 - Y)
  have hD : Tendsto D (𝓝[>] 0 ×ˢ atTop) (𝓝 (Y ^ 2)) := by
    simpa only [D, zero_pow two_ne_zero, mul_zero, add_zero] using
      (((outer_mass_small (m := m)).pow 2).const_mul (1 - Y)).const_add (Y ^ 2)
  have hq := (hN.div hD (sq_pos_of_pos hy.1).ne').log (div_pos hd (sq_pos_of_pos hy.1)).ne'
  have hR := tendsto_line3_regulators hm hT hs tendsto_const_nhds
  have h := ((hR.mul hq).sub htail).const_mul W
  have hvalue : W * (1 / (s + T) * log ((1 - Y) / Y ^ 2) -
      log (1 + (s + T) / (g 0 / c)) / (s + T)) = ladderOuterLimitLeading T Y x := by
    unfold ladderOuterLimitLeading W s g c
    dsimp only
    ring
  rw [hvalue] at h
  refine h.congr' ?_
  filter_upwards [eventually_regRange one_pos 1] with p hp
  let a := p.1 / m
  let b := p.2 / m
  have ha : 0 < a := div_pos hp.1 hm
  have hb₀ : 0 < b := div_pos (one_pos.trans hp.2.2) hm
  have hab : a ≤ b := div_le_div_of_nonneg_right (hp.2.1.le.trans hp.2.2.le) hm.le
  have he : log (g b / g a) - 2 * log b = log (N p / D p) := by
    have hn : 0 < N p := add_pos_of_pos_of_nonneg hd (div_nonneg (sq_nonneg _) (sq_nonneg _))
    have hd₀ : 0 < D p := add_pos_of_pos_of_nonneg (sq_pos_of_pos hy.1)
      (mul_nonneg hd.le (sq_nonneg _))
    have e : g b / g a = b ^ 2 * (N p / D p) := by
      unfold g ladderOuterShift N D
      change (x * (Y ^ 2 + (1 - Y) * b ^ 2) / (1 - x)) /
        (x * (Y ^ 2 + (1 - Y) * a ^ 2) / (1 - x)) =
          b ^ 2 * ((1 - Y + Y ^ 2 / b ^ 2) / (Y ^ 2 + (1 - Y) * a ^ 2))
      have hA : Y ^ 2 + (1 - Y) * a ^ 2 ≠ 0 := hd₀.ne'
      field_simp [hx.1.ne', hd'.ne', hA, hb₀.ne']
      ring
    rw [e, Real.log_mul (sq_pos_of_pos hb₀).ne' (div_pos hn hd₀).ne', Real.log_pow]
    push_cast
    ring
  change _ = W * ((∫ z in Ioi (0 : ℝ),
    (R p (s + g a / (z + c)) - R p (s + g b / (z + c))) / (z + c)) - R p s * (2 * log b))
  rw [(integral_ladderOuterLeading_log ha hab hT hs hc (hg a) (horder ha.le hab)).2]
  simp only [Pi.div_apply, Function.comp_apply]
  rw [← he]
  dsimp only [R, a, b]
  ring

/-- The logarithm-subtracted outer leading integral converges at fixed spectral mass. -/
theorem tendsto_ladderOuterLeadingCentered {m T : ℝ} (hm : 0 < m) (hT : 0 < T) :
    Tendsto (fun p : ℝ × ℝ => ∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1,
      ladderOuterLeadingCentered (p.1 / m) (p.2 / m) T Y x)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1,
        ladderOuterLimitLeading T Y x)) := by
  let G := fun Y : ℝ => (1 - log (1 - Y) - 2 * log Y) / T + 1 / √T
  have hlog : IntervalIntegrable Real.log volume 0 1 := intervalIntegral.intervalIntegrable_log'
  have hlog' : IntervalIntegrable (fun x : ℝ => log (1 - x)) volume 0 1 := by
    simpa only [sub_self, sub_zero] using hlog.symm.comp_sub_left 1
  have hG : IntegrableOn G (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      ((((intervalIntegrable_const.sub hlog').sub (hlog.const_mul 2)).div_const T).add
        intervalIntegrable_const)
  refine tendsto_setC_iterated_unit_integral hG (integrableOn_const (C := (0 : ℝ)) (by simp))
    (Eventually.of_forall fun p => ?_) ?_ (fun _ hy _ hx => tendsto_outer_leading_slice hm hT hy hx)
  · let a := p.1 / m
    let b := p.2 / m
    have hR : Measurable (line3 1 a b T) :=
      (measurable_line3 1 a b).comp (measurable_const.prodMk measurable_id)
    have hs := measurable_shellArg 1
    have hRad : Measurable (fun u : (ℝ × ℝ) × ℝ =>
        let c := u.1.1 * (1 - u.1.1)
        let s := shellArg 1 u.1.2
        (line3 1 a b T (s + ladderOuterShift a u.1.1 u.1.2 / (u.2 + c)) -
          line3 1 a b T (s + ladderOuterShift b u.1.1 u.1.2 / (u.2 + c))) / (u.2 + c)) := by
      dsimp only [ladderOuterShift]
      fun_prop
    have hInt := (hRad.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioi 0))).measurable
    exact (show Measurable (fun u : ℝ × ℝ => u.1 * u.2 ^ 2 / 2) by fun_prop).mul
      (hInt.sub ((hR.comp (hs.comp measurable_snd)).mul_const _))
  · filter_upwards [eventually_regRange hm m] with p hp
    intro Y hy x hx
    rw [Real.norm_eq_abs, add_zero]
    exact abs_ladderOuterLeading_centered_slice_le (div_pos hp.1 hm)
      ((div_le_one hm).2 hp.2.1.le) ((one_le_div hm).2 hp.2.2.le) hT hy hx

end
end QED.ChainPilot.Cubic
end
