/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCRegBndLadderLimIn
public import QED.ChainProof.SetCRegBndLadderFrame
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Fixed spectral mass limits for the outer ladder

Separate the leading radial logarithm before passing to the single spectral
pole. The regular radial term is dominated by an inverse square at each
fixed compact parameter pair.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory
open QED.WickModel (Params)

namespace QED.ChainProof.SetCRegDisp

open QED.ChainProof.SetCUnitM
open QED.TwoLoop.UnitLLink

private theorem outer_shell_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < shellArg 1 x := by
  simp only [shellArg, QED.TwoLoop.UnitVPLink.photonVar, one_pow, one_mul]
  exact div_pos (sq_pos_of_pos hx.1) (sub_pos.mpr hx.2)

private theorem outer_mass_small {m : ℝ} :
    Tendsto (fun p : ℝ × ℝ => p.1 / m) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
  have h : Tendsto (fun p : ℝ × ℝ => p.1) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  simpa only [zero_div] using h.div_const m

private theorem outer_shift_nonneg (la : ℝ) {Y x : ℝ} (hY : Y ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) : 0 ≤ ladderOuterShift la Y x :=
  div_nonneg (mul_nonneg hx.1.le (add_nonneg (sq_nonneg _)
    (mul_nonneg (sub_nonneg.mpr hY.2.le) (sq_nonneg _)))) (sub_nonneg.mpr hx.2.le)

private theorem outer_shift_atTop {Y x : ℝ} (hY : Y ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) : Tendsto (fun la => ladderOuterShift la Y x) atTop atTop := by
  have h := (tendsto_pow_atTop (n := 2) two_ne_zero).const_mul_atTop (sub_pos.mpr hY.2)
  exact (tendsto_div_const_atTop_of_pos (sub_pos.mpr hx.2)).2
    ((tendsto_atTop_add_const_left _ (Y ^ 2) h).const_mul_atTop hx.1)

/-- The regular part of the outer ladder radial integrand with one spectral pole. -/
noncomputable def ladderOuterLimitResidual (T Y x w : ℝ) : ℝ :=
  let c := Y * (1 - Y)
  let r := c / w
  let Q := x * (3 * Y - 2) + (1 - x) * (4 * Y - Y ^ 2 - 2) - 2 * c * (1 - x) ^ 2 / x
  let S := shellArg 1 x + ladderOuterShift 0 Y x / w
  Y * x ^ 2 / (2 * w) * (8 * r - 9 * r ^ 2) * (1 / (S + T)) -
    Y * x ^ 3 / (2 * (1 - x) * w ^ 2) * (Q * (1 - r)) * (-(1 / (S + T) ^ 2))

private theorem tendsto_outer_remainder_slice {m T Y x : ℝ} (hm : 0 < m) (hT : 0 < T)
    (hy : Y ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) (heavy : Bool) :
    Tendsto (fun p : ℝ × ℝ => ∫ w in Ioi (Y * (1 - Y)),
      ladderOuterRemainder (vpPhotonT 1 (p.1 / m) (p.2 / m) T)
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
  · have hR : Measurable (vpPhotonT 1 (p.1 / m) (p.2 / m) T) := by
      unfold vpPhotonT QED.TwoLoop.UnitVPLink.photonD
      fun_prop
    have hD := measurable_deriv (vpPhotonT 1 (p.1 / m) (p.2 / m) T)
    exact (show Measurable (fun w =>
      ladderOuterRemainder (vpPhotonT 1 (p.1 / m) (p.2 / m) T) (M p) Y x w) from by
      unfold ladderOuterRemainder
      dsimp only
      fun_prop).aestronglyMeasurable
  · filter_upwards [eventually_regRange one_pos 1] with p hp
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    have hw₀ := hc.trans hw
    let R := vpPhotonT 1 (p.1 / m) (p.2 / m) T
    let S := s + ladderOuterShift (M p) Y x / w
    let r := c / w
    have hS : s ≤ S := le_add_of_nonneg_right
      (div_nonneg (outer_shift_nonneg _ hy hx) hw₀.le)
    have hSp : 0 < S := hs.trans_le hS
    have ha := div_pos hp.1 hm
    have hab := div_le_div_of_nonneg_right (hp.2.1.le.trans hp.2.2.le) hm.le
    have hR0 : 0 ≤ R S := vpPhotonT_nonneg ha (ha.trans_le hab) hT one_pos hSp.le
    have hRg := vpPhotonT_le_single one_pos ha hab hT hSp.le
    rw [one_pow, mul_one] at hRg
    have hRb : R S ≤ 1 / T :=
      hRg.trans (one_div_le_one_div_of_le hT (le_add_of_nonneg_left hSp.le))
    have hDb := mul_abs_deriv_vpPhotonT_le one_pos ha hab hT hSp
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
      have hR := tendsto_vpPhotonT_regulators hm hT hS₀ hS
      have hD := tendsto_deriv_vpPhotonT_regulators hm hT hS₀ hS
      have hh := (hR.const_mul (A / w * (8 * (c / w) - 9 * (c / w) ^ 2))).sub
        (hD.const_mul (B / w ^ 2 * (Q * (1 - c / w))))
      simpa only [Function.comp_def, Bool.false_eq_true, ↓reduceIte, ladderOuterLimitResidual,
        A, B, d, Q, S, c, s, div_div, neg_div, M] using hh
    · have hM : Tendsto (fun p : ℝ × ℝ => p.2 / m) (𝓝[>] 0 ×ˢ atTop) atTop :=
        (tendsto_div_const_atTop_of_pos hm).2 tendsto_snd
      have hS : Tendsto (fun p : ℝ × ℝ => S (p.2 / m)) (𝓝[>] 0 ×ˢ atTop) atTop :=
        tendsto_atTop_add_const_left _ s
          ((tendsto_div_const_atTop_of_pos hw₀).2 ((outer_shift_atTop hy hx).comp hM))
      obtain ⟨hR, hD⟩ := tendsto_vpPhotonT_and_deriv_atTop hm hT hS
      simpa only [↓reduceIte, mul_zero, sub_zero] using
        (hR.const_mul (A / w * (8 * (c / w) - 9 * (c / w) ^ 2))).sub
          (hD.const_mul (B / w ^ 2 * (Q * (1 - c / w))))

/-- The regular outer integral converges for the light mass and vanishes for the heavy mass. -/
theorem tendsto_ladderOuterRemainder {m T : ℝ} (hm : 0 < m) (hT : 0 < T) (heavy : Bool) :
    Tendsto (fun p : ℝ × ℝ => ∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1,
      ∫ w in Ioi (Y * (1 - Y)), ladderOuterRemainder (vpPhotonT 1 (p.1 / m) (p.2 / m) T)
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
    have hR : Measurable (vpPhotonT 1 a b T) :=
      (measurable_vpPhotonT 1 a b).comp (measurable_const.prodMk measurable_id)
    have hD := measurable_deriv (vpPhotonT 1 a b T)
    have hRad : Measurable (fun u : (ℝ × ℝ) × ℝ =>
        ladderOuterRemainder (vpPhotonT 1 a b T) la u.1.1 u.1.2
          (u.1.1 * (1 - u.1.1) + u.2)) := by
      unfold ladderOuterRemainder ladderOuterShift shellArg QED.TwoLoop.UnitVPLink.photonVar
      dsimp only
      fun_prop
    change Measurable (fun u : ℝ × ℝ => ∫ w in Ioi (u.1 * (1 - u.1)),
      ladderOuterRemainder (vpPhotonT 1 a b T) la u.1 u.2 w)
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
      vpPhotonT 1 (p.1 / m) (p.2 / m) T (s + u) / u)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (log (1 + (s + T) / k) / (s + T))) := by
  let R := fun p : ℝ × ℝ => vpPhotonT 1 (p.1 / m) (p.2 / m) T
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
    · have hR : Measurable (R p) := by unfold R vpPhotonT QED.TwoLoop.UnitVPLink.photonD; fun_prop
      exact ((show Measurable (fun u => R p (s + u) / u) by
        fun_prop).indicator measurableSet_Ioc).aestronglyMeasurable
    · filter_upwards [eventually_regRange one_pos 1] with p hp
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu₀ := hk.trans hu
      have ha := div_pos hp.1 hm
      have hab := div_le_div_of_nonneg_right (hp.2.1.le.trans hp.2.2.le) hm.le
      have hx := (add_pos hs hu₀).le
      have hh := vpPhotonT_le_single one_pos ha hab hT hx
      rw [one_pow, mul_one] at hh
      by_cases hmem : u ∈ Ioc (lo p) (hi p)
      · dsimp only [f]
        rw [indicator_of_mem hmem, Real.norm_of_nonneg (div_nonneg
          (vpPhotonT_nonneg ha (ha.trans_le hab) hT one_pos hx) hu₀.le)]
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
      have hh := (tendsto_vpPhotonT_regulators hm hT (add_pos hs hu₀)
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

/-- The finite leading outer term for a single spectral photon. -/
noncomputable def ladderOuterLimitLeading (T Y x : ℝ) : ℝ :=
  let c := Y * (1 - Y)
  let s := shellArg 1 x
  let K := ladderOuterShift 0 Y x / c
  Y * x ^ 2 / 2 * ((log ((1 - Y) / Y ^ 2) - log (1 + (s + T) / K)) / (s + T))

private theorem tendsto_outer_leading_slice {m T Y x : ℝ} (hm : 0 < m) (hT : 0 < T)
    (hy : Y ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun p : ℝ × ℝ => ladderOuterLeadingCentered (p.1 / m) (p.2 / m) T Y x)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (ladderOuterLimitLeading T Y x)) := by
  let c := Y * (1 - Y)
  let s := shellArg 1 x
  let g := fun la => ladderOuterShift la Y x
  let R := fun p : ℝ × ℝ => vpPhotonT 1 (p.1 / m) (p.2 / m) T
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
  have hR := tendsto_vpPhotonT_regulators hm hT hs tendsto_const_nhds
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
    have hR : Measurable (vpPhotonT 1 a b T) :=
      (measurable_vpPhotonT 1 a b).comp (measurable_const.prodMk measurable_id)
    have hs := measurable_shellArg 1
    have hRad : Measurable (fun u : (ℝ × ℝ) × ℝ =>
        let c := u.1.1 * (1 - u.1.1)
        let s := shellArg 1 u.1.2
        (vpPhotonT 1 a b T (s + ladderOuterShift a u.1.1 u.1.2 / (u.2 + c)) -
          vpPhotonT 1 a b T (s + ladderOuterShift b u.1.1 u.1.2 / (u.2 + c))) / (u.2 + c)) := by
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

private theorem ladderDressedRadial_outer_eq (R : ℝ → ℝ) (la : ℝ) {Y x z : ℝ}
    (hx : x ∈ Ioo 0 1) (ha : 0 < z + Y * (1 - Y)) :
    let a := z + Y * (1 - Y)
    ladderDressedRadial R true (la ^ 2) Y x z =
      Y * x ^ 2 / 2 * (R (shellArg 1 x + ladderOuterShift la Y x / a) / a) +
        ladderOuterRemainder R la Y x a := by
  intro a
  let v := a * (1 - x) / x
  let s := shellArg 1 x + ladderOuterShift la Y x / a
  let P := Y * x * (1 - x) / 2
  have hn := (sub_pos.mpr hx.2).ne'
  have han : a ≠ 0 := ha.ne'
  have es : (Y ^ 2 + a * x + la ^ 2 * (1 - Y)) / v = s := by
    simp only [s, shellArg, QED.TwoLoop.UnitVPLink.photonVar, one_pow, one_mul,
      ladderOuterShift, v]
    field_simp [hn, hx.1.ne', han]
    ring
  have e₁ : P / v = Y * x ^ 2 / (2 * a) := by
    unfold P v
    field_simp [hn, hx.1.ne', han]
  have e₂ : P / v ^ 2 = Y * x ^ 3 / (2 * (1 - x) * a ^ 2) := by
    unfold P v
    field_simp [hn, hx.1.ne', han]
  let r := Y * (1 - Y) / a
  let Q := x * (3 * Y - 2) + (1 - x) * (4 * Y - Y ^ 2 - 2) -
    2 * (Y * (1 - Y)) * (1 - x) ^ 2 / x
  change P / v * (1 + 8 * r - 9 * r ^ 2) *
      R ((Y ^ 2 + a * x + la ^ 2 * (1 - Y)) / v) -
      P / v ^ 2 * (Q * (1 - r)) * deriv R ((Y ^ 2 + a * x + la ^ 2 * (1 - Y)) / v) =
    Y * x ^ 2 / 2 * (R s / a) +
      (Y * x ^ 2 / (2 * a) * (8 * r - 9 * r ^ 2) * R s -
        Y * x ^ 3 / (2 * (1 - x) * a ^ 2) * (Q * (1 - r)) * deriv R s)
  rw [es, e₁, e₂]
  ring_nf

private theorem ladderOuter_slice_eq {p q T Y x : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T) (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    let R := vpPhotonT 1 p q T
    let J := fun la => ∫ a in Ioi (Y * (1 - Y)), ladderOuterRemainder R la Y x a
    let H := Y * x ^ 2 / 2 * R (shellArg 1 x) * (2 * Real.log q)
    (∫ z in Ioi (0 : ℝ), ladderDressedRadial R true (p ^ 2) Y x z -
      ladderDressedRadial R true (q ^ 2) Y x z) =
      (ladderOuterLeadingCentered p q T Y x + H + J p) - J q := by
  intro R J H
  let s := shellArg 1 x
  let c := Y * (1 - Y)
  let A := ladderOuterShift p Y x
  let B := ladderOuterShift q Y x
  let L := fun z => (R (s + A / (z + c)) - R (s + B / (z + c))) / (z + c)
  let W := Y * x ^ 2 / 2
  let E := fun la z => ladderOuterRemainder R la Y x (c + z)
  have hc : 0 < c := mul_pos hY.1 (sub_pos.mpr hY.2)
  have hs : 0 < s := by
    simpa only [s, shellArg, QED.TwoLoop.UnitVPLink.photonVar, one_pow, one_mul] using
      div_pos (sq_pos_of_pos hx.1) (sub_pos.mpr hx.2)
  have hA : 0 < A := by unfold A ladderOuterShift; positivity [hY.1, hx.1, hY.2, hx.2]
  have hAB : A ≤ B := by
    unfold A B ladderOuterShift
    gcongr
    · exact (sub_pos.mpr hx.2).le
    · exact hx.1.le
    · exact (sub_pos.mpr hY.2).le
  have hL : IntegrableOn (fun z => W * L z) (Ioi 0) :=
    (integral_ladderOuterLeading_log hp hpq hT hs hc hA hAB).1.const_mul W
  have hE (la : ℝ) : IntegrableOn (E la) (Ioi 0) := by
    have h := (measurePreserving_add_left volume c).integrableOn_comp_preimage
      (measurableEmbedding_addLeft c)
      (s := Ioi c) (f := ladderOuterRemainder R la Y x)
    have hpre : (fun z => c + z) ⁻¹' Ioi c = Ioi 0 := by ext z; simp
    rw [hpre] at h
    exact h.mpr (abs_integral_ladderOuterRemainder_le la hp hpq hT hY hx).1
  have hJ (la : ℝ) : ∫ z in Ioi (0 : ℝ), E la z = J la :=
    photonTail_eq_Ioi (ladderOuterRemainder R la Y x) c
  have ee : (fun z => ladderDressedRadial R true (p ^ 2) Y x z -
      ladderDressedRadial R true (q ^ 2) Y x z) =ᵐ[volume.restrict (Ioi 0)]
      fun z => (W * L z + E p z) - E q z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have ha : 0 < z + c := add_pos hz hc
    rw [ladderDressedRadial_outer_eq R p hx ha, ladderDressedRadial_outer_eq R q hx ha]
    simp only [W, L, E, add_comm c z, s, A, B]
    ring
  rw [integral_congr_ae ee]
  have he : (∫ z in Ioi (0 : ℝ), (W * L z + E p z) - E q z) =
      ((∫ z in Ioi (0 : ℝ), W * L z) + ∫ z in Ioi (0 : ℝ), E p z) - ∫ z in Ioi (0 : ℝ), E q z :=
    (integral_sub (hL.add (hE p)) (hE q)).trans
      (congrArg (· - ∫ z in Ioi (0 : ℝ), E q z) (integral_add hL (hE p)))
  rw [he, hJ, hJ, integral_const_mul]
  unfold ladderOuterLeadingCentered H L W
  ring

private theorem integral_add_add_sub {f g h k : ℝ → ℝ} {s : Set ℝ}
    (hf : IntegrableOn f s) (hg : IntegrableOn g s)
    (hh : IntegrableOn h s) (hk : IntegrableOn k s) :
    (∫ x in s, f x + g x + h x - k x) =
      (∫ x in s, f x) + (∫ x in s, g x) + (∫ x in s, h x) - ∫ x in s, k x :=
  (integral_sub ((hf.add hg).add hh) hk).trans
    (congrArg (· - ∫ x in s, k x) ((integral_add (hf.add hg) hh).trans
      (congrArg (· + ∫ x in s, h x) (integral_add hf hg))))

/-- The actual outer ladder placement with its heavy logarithm separated. -/
theorem uBDT_ladder_outer_eq_centered (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m)
    {p q T : ℝ} (hp : 0 < p) (hpq : p < q) (hT : 1 ≤ T)
    (hpa : p / P.m ≤ 1) (hqb : 1 ≤ q / P.m)
    (hpT : (p / P.m) ^ 2 ≠ T) (hqT : (q / P.m) ^ 2 ≠ T) :
    let a := p / P.m
    let b := q / P.m
    let F := ∫ x in (0 : ℝ)..1, QED.TwoLoop.VPUnit.regKernel T (a ^ 2) (b ^ 2) x
    let R := vpPhotonT 1 a b T
    let L := ladderOuterLeadingCentered a b T
    let J := fun la Y x => ∫ z in Ioi (Y * (1 - Y)), ladderOuterRemainder R la Y x z
    let K := fun f : ℝ → ℝ → ℝ => ∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, f Y x
    64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * uBDT P 0 p q T).re -
      Real.log b / 2 * F = K L + (K (J a) - K (J b)) := by
  intro a b F R L J K
  have ha : 0 < a := div_pos hp hm
  have hab : a ≤ b := hpa.trans hqb
  have hpos := zero_lt_one.trans_le hT
  let H := fun Y x => Y * x ^ 2 / 2 * R (shellArg 1 x) * (2 * Real.log b)
  have hEq := uBDT_ladder_eq_integral_ladderDressedRadial P he hm true hp hpq hpos hpT hqT
  change _ = (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, ∫ z in Ioi (0 : ℝ),
    ladderDressedRadial R true (a ^ 2) Y x z - ladderDressedRadial R true (b ^ 2) Y x z) at hEq
  simp only [↓reduceIte] at hEq
  rw [hEq]
  obtain ⟨hLx, hLy, _⟩ := abs_integral_ladderOuterLeadingCentered_le ha hpa hqb hT
  obtain ⟨hAx, hAy, _⟩ := abs_integral_integral_ladderOuterRemainder_le a ha hab hpos
  obtain ⟨hBx, hBy, _⟩ := abs_integral_integral_ladderOuterRemainder_le b ha hab hpos
  let K := fun x => x ^ 2 * R (shellArg 1 x) * Real.log b
  have hK : IntegrableOn K (Ioo 0 1) := by
    have hmR : Measurable R := (measurable_vpPhotonT 1 a b).comp
      (measurable_const.prodMk measurable_id)
    have hKmeas : Measurable K := by
      unfold K
      exact ((measurable_id.pow_const (2 : ℕ)).mul (hmR.comp (measurable_shellArg 1))).mul_const _
    refine Measure.integrableOn_of_bounded (M := |Real.log b| / T) (by simp)
      hKmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hs := shellArg_nonneg 1 (Ioo_subset_Icc_self hx)
    have hR := vpPhotonT_nonneg ha (ha.trans_le hab) hpos one_pos hs
    have hR' := vpPhotonT_le_single one_pos ha hab hpos hs
    change 0 ≤ R (shellArg 1 x) at hR
    change R (shellArg 1 x) ≤ _ at hR'
    rw [one_pow, mul_one] at hR'
    unfold K
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) hR)]
    have ht := hR'.trans (one_div_le_one_div_of_le hpos (le_add_of_nonneg_left hs))
    exact (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left hR (pow_le_one₀ hx.1.le hx.2.le)).trans ht)
      (abs_nonneg _)).trans_eq (by ring)
  have eh (Y x : ℝ) : H Y x = Y * K x := by unfold H K; ring
  have hHx (Y : ℝ) : IntegrableOn (H Y) (Ioo 0 1) := by
    rw [show H Y = fun x => Y * K x from funext (eh Y)]
    exact hK.const_mul Y
  have hHy : IntegrableOn (fun Y => ∫ x in Ioo (0 : ℝ) 1, H Y x) (Ioo 0 1) := by
    simp_rw [eh, integral_const_mul]
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      ((continuous_id.mul continuous_const).intervalIntegrable _ _)
  let I := fun f : ℝ → ℝ → ℝ => ∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, f Y x
  have eH : I H = Real.log b / 2 * F := by
    simpa only [I, H, F, R, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo] using integral_ladderOuter_log_coefficient a b T
  have eI : (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, ∫ z in Ioi (0 : ℝ),
      ladderDressedRadial R true (a ^ 2) Y x z - ladderDressedRadial R true (b ^ 2) Y x z) =
      (I L + I H + I (J a)) - I (J b) := by
    have e : (fun Y => ∫ x in Ioo (0 : ℝ) 1, ∫ z in Ioi (0 : ℝ),
        ladderDressedRadial R true (a ^ 2) Y x z - ladderDressedRadial R true (b ^ 2) Y x z) =ᵐ[
          volume.restrict (Ioo 0 1)] fun Y =>
          ((∫ x in Ioo (0 : ℝ) 1, L Y x) + (∫ x in Ioo (0 : ℝ) 1, H Y x) +
            ∫ x in Ioo (0 : ℝ) 1, J a Y x) - ∫ x in Ioo (0 : ℝ) 1, J b Y x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with Y hY
      calc
        _ = ∫ x in Ioo (0 : ℝ) 1, (L Y x + H Y x + J a Y x) - J b Y x :=
          setIntegral_congr_fun measurableSet_Ioo fun x hx => ladderOuter_slice_eq ha hab hpos hY hx
        _ = _ := integral_add_add_sub (hLx Y hY) (hHx Y) (hAx Y hY) (hBx Y hY)
    rw [integral_congr_ae e]
    exact integral_add_add_sub hLy hHy hAy hBy
  rw [eI, eH, show I L + Real.log b / 2 * F + I (J a) - I (J b) - Real.log b / 2 * F =
    I L + (I (J a) - I (J b)) by ring]

end QED.ChainProof.SetCRegDisp
