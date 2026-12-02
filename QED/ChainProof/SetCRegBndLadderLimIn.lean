/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCRegBndPhotonLimit
public import QED.ChainProof.SetCRegBndLadderCenter
import QED.ChainProof.SetCRegBndDeriv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import QED.TwoLoop.UnitSCLimitTotal
import QED.ChainProof.SetCKRegLOutR2

/-!
# Scalar limits for the ladder placement

The dressed Pauli moment and the finite part of a moving photon tail have
single-pole limits. The ordinary charge subtraction cancels the ladder's
soft integral and half of the heavy logarithm.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory

namespace QED.ChainProof.SetCRegDisp

open QED.TwoLoop.UnitLLink QED.TwoLoop.VPUnit

private theorem abs_photonTail_diff_le {a b T s t : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hT : 0 < T) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    let R := vpPhotonT 1 a b T
    |photonTail R s - photonTail R t| ≤ (1 / T) * |s - t| := by
  intro R
  have h {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
      |photonTail R u - photonTail R v| ≤ (1 / T) * (v - u) := by
    have hi : IntegrableOn R (Ioi u) := by
      have hh := integrableOn_vpPhotonT_shift ha (ha.trans_le hab) hT one_pos hu
      exact ((measurePreserving_add_left volume u).integrableOn_comp_preimage
        (measurableEmbedding_addLeft u) (s := Ioi u) (f := R)).1 (by
          rw [show (fun x : ℝ => u + x) ⁻¹' Ioi u = Ioi 0 by ext x; simp]
          exact hh)
    rw [photonTail_eq_Ioi, photonTail_eq_Ioi, intervalIntegral.integral_Ioi_sub_Ioi hi huv,
      ← Real.norm_eq_abs]
    rw [← abs_of_nonneg (sub_nonneg.mpr huv)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const (f := R) fun x hx => ?_
    rw [uIoc_of_le huv] at hx
    have hx₀ := hu.trans hx.1.le
    rw [Real.norm_of_nonneg (vpPhotonT_nonneg ha (ha.trans_le hab) hT one_pos hx₀)]
    have hb := vpPhotonT_le_single one_pos ha hab hT hx₀
    rw [one_pow, mul_one] at hb
    exact hb.trans (one_div_le_one_div_of_le hT (le_add_of_nonneg_left hx₀))
  rcases le_total s t with hst | hts
  · rw [abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact h hs hst
  · rw [abs_sub_comm (photonTail R s), abs_of_nonneg (sub_nonneg.mpr hts)]
    exact h ht hts

/-- The subtracted tail converges at a nonnegative moving cutoff with a finite limit. -/
theorem tendsto_vpPhotonTail_diff_moving {m T s₀ : ℝ}
    (hm : 0 < m) (hT : 0 < T) (hs₀ : 0 ≤ s₀) {s : ℝ × ℝ → ℝ}
    (hs : Tendsto s (𝓝[>] 0 ×ˢ atTop) (𝓝 s₀))
    (hsn : ∀ᶠ p in 𝓝[>] 0 ×ˢ atTop, 0 ≤ s p) :
    Tendsto (fun p : ℝ × ℝ =>
      photonTail (vpPhotonT 1 (p.1 / m) (p.2 / m) T) 0 -
        photonTail (vpPhotonT 1 (p.1 / m) (p.2 / m) T) (s p))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (Real.log (1 + s₀ / T))) := by
  let R := fun p : ℝ × ℝ => vpPhotonT 1 (p.1 / m) (p.2 / m) T
  have hsmall : Tendsto (fun p => photonTail (R p) s₀ - photonTail (R p) (s p))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
    have hb := ((tendsto_const_nhds (x := s₀)).sub hs).abs.const_mul (1 / T)
    rw [sub_self, abs_zero, mul_zero] at hb
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_regRange one_pos 1, hsn] with p hp hsp
    rw [Real.norm_eq_abs]
    exact abs_photonTail_diff_le (div_pos hp.1 hm)
      (div_le_div_of_nonneg_right (hp.2.1.le.trans hp.2.2.le) hm.le) hT hs₀ hsp
  have h := (tendsto_vpPhotonTail_diff_regulators hm hT hs₀).add hsmall
  rw [add_zero] at h
  refine h.congr fun p => ?_
  dsimp only [R]
  ring

/-- The dressed Pauli integral converges to the ordinary one at the spectral mass. -/
theorem tendsto_integral_regKernel_regulators {m T : ℝ} (hm : 0 < m) (hT : 0 < T) :
    Tendsto (fun p : ℝ × ℝ =>
      ∫ x in (0 : ℝ)..1, regKernel T ((p.1 / m) ^ 2) ((p.2 / m) ^ 2) x)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (oneLoopF2 1 √T)) := by
  simp_rw [← integral_ladderSoft_coefficient_eq]
  have hs : (∫ x in (0 : ℝ)..1, x ^ 2 / (shellArg 1 x + T)) = oneLoopF2 1 √T := by
    unfold oneLoopF2
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [QED.TwoLoop.UnitVPLink.ae_ne_one] with x hx₁ _
    simp only [shellArg, QED.TwoLoop.UnitVPLink.photonVar, ladderInnerMass,
      one_pow, mul_one, one_mul, Real.sq_sqrt hT.le]
    have hn : 1 - x ≠ 0 := sub_ne_zero.mpr hx₁.symm
    rw [div_add' _ _ _ hn, div_div_eq_mul_div]
    ring
  rw [← hs]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => 1 / T) (Eventually.of_forall fun p => ?_) ?_ intervalIntegrable_const ?_
  · have hR : Measurable (fun x =>
        vpPhotonT 1 (p.1 / m) (p.2 / m) T (shellArg 1 x)) :=
      (measurable_vpPhotonT 1 (p.1 / m) (p.2 / m)).comp
        (measurable_const.prodMk (measurable_shellArg 1))
    exact ((measurable_id.pow_const (2 : ℕ)).mul hR).aestronglyMeasurable
  · filter_upwards [eventually_regRange one_pos 1] with p hp
    refine Eventually.of_forall fun x hx => ?_
    rw [uIoc_of_le zero_le_one] at hx
    have ha := div_pos hp.1 hm
    have hb := div_pos (one_pos.trans hp.2.2) hm
    have hab := div_le_div_of_nonneg_right (hp.2.1.le.trans hp.2.2.le) hm.le
    have hx' := shellArg_nonneg 1 (Ioc_subset_Icc_self hx)
    have hR := vpPhotonT_nonneg ha hb hT one_pos hx'
    have hR' := vpPhotonT_le_single one_pos ha hab hT hx'
    rw [one_pow, mul_one] at hR'
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hR)]
    exact (mul_le_of_le_one_left hR (pow_le_one₀ hx.1.le hx.2)).trans
      (hR'.trans (one_div_le_one_div_of_le hT (le_add_of_nonneg_left hx')))
  · filter_upwards [QED.TwoLoop.UnitVPLink.ae_ne_one] with x hx₁ hx
    rw [uIoc_of_le zero_le_one] at hx
    have hx' : 0 < shellArg 1 x := by
      simp only [shellArg, QED.TwoLoop.UnitVPLink.photonVar, one_pow, one_mul]
      exact div_pos (sq_pos_of_pos hx.1) (sub_pos.mpr (lt_of_le_of_ne hx.2 hx₁))
    simpa only [mul_one_div] using
      (tendsto_vpPhotonT_regulators hm hT hx' tendsto_const_nhds).const_mul (x ^ 2)

private theorem tendsto_outerSoftJ_atTop : Tendsto outerSoftJ atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_const_div_sq 1)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
    unfold outerSoftJ
    exact intervalIntegral.integral_nonneg zero_le_one fun x hx =>
      div_nonneg (mul_nonneg hx.1 (pow_nonneg (sub_nonneg.mpr hx.2) _))
        (ladderInnerMass_pos one_pos (zero_lt_one.trans_le hb) hx).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
    have hb₀ := zero_lt_one.trans_le hb
    have hi : IntervalIntegrable (fun x : ℝ => x * (1 - x) ^ 3 / ladderInnerMass 1 b x)
        volume 0 1 := by
      refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
      exact (show Continuous (fun x : ℝ => x * (1 - x) ^ 3) by fun_prop).continuousOn.div
        (by unfold ladderInnerMass; fun_prop)
        (fun x hx => (ladderInnerMass_pos one_pos hb₀ hx).ne')
    have h := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hi
      (intervalIntegrable_const (c := 1 / b ^ 2)) fun x hx => ?_
    · simpa only [outerSoftJ, intervalIntegral.integral_const, sub_zero, one_smul] using h
    · have hd := sub_pos.mpr hx.2
      have hM : (1 - x) * b ^ 2 ≤ ladderInnerMass 1 b x := by
        simp only [ladderInnerMass, one_pow, mul_one]
        exact le_add_of_nonneg_left (sq_nonneg _)
      calc
        _ ≤ (x * (1 - x) ^ 3) / ((1 - x) * b ^ 2) :=
          div_le_div_of_nonneg_left (by positivity [hx.1]) (by positivity) hM
        _ = (x * (1 - x) ^ 2) / b ^ 2 := by field_simp [hd.ne', hb₀.ne']
        _ ≤ _ := by
          have hd2 : (1 - x) ^ 2 ≤ 1 := pow_le_one₀ hd.le (by linarith only [hx.1])
          have hx2 := mul_le_mul hx.2.le hd2 (sq_nonneg _) zero_le_one
          rw [one_mul] at hx2
          exact div_le_div_of_nonneg_right hx2 (sq_nonneg _)

open QED.TwoLoop.UnitSCLimit

private theorem integral_ladder_heavy_log :
    (∫ x in (0 : ℝ)..1, x / 2 * log (1 - x)) = -(3 / 8) := by
  have h : IntervalIntegrable Real.log volume 0 1 := intervalIntegral.intervalIntegrable_log'
  have hg : IntervalIntegrable (fun x : ℝ => log (1 - x)) volume 0 1 := by
    simpa only [sub_self, sub_zero] using h.symm.comp_sub_left (1 : ℝ)
  have hw : IntervalIntegrable (fun x : ℝ => (1 - 2 * x) * log (1 - x)) volume 0 1 :=
    hg.continuousOn_mul (by fun_prop)
  calc
    _ = ∫ x in (0 : ℝ)..1, 1 / 4 * (log (1 - x) - (1 - 2 * x) * log (1 - x)) := by
      exact intervalIntegral.integral_congr fun x _ => by ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hg hw,
        integral_log_one_sub_unit, integral_one_sub_two_mul_log_one_sub]
      norm_num

private theorem tendsto_ladder_heavy_log :
    Tendsto (fun b : ℝ => ∫ x in (0 : ℝ)..1, x / 2 * log (1 - x + x ^ 2 / b ^ 2))
      atTop (𝓝 (-(3 / 8))) := by
  rw [← integral_ladder_heavy_log]
  have hlog : IntervalIntegrable (fun x : ℝ => log (1 - x)) volume 0 1 := by
    have h : IntervalIntegrable Real.log volume 0 1 := intervalIntegral.intervalIntegrable_log'
    simpa only [sub_self, sub_zero] using h.symm.comp_sub_left (1 : ℝ)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun x => -log (1 - x)) (Eventually.of_forall fun b =>
      (show Measurable (fun x : ℝ => x / 2 * log (1 - x + x ^ 2 / b ^ 2)) by
        fun_prop).aestronglyMeasurable) ?_ hlog.neg ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
    filter_upwards [QED.TwoLoop.UnitVPLink.ae_ne_one] with x hx₁ hx
    rw [uIoc_of_le zero_le_one] at hx
    have d := sub_pos.mpr (lt_of_le_of_ne hx.2 hx₁)
    have hnum := div_nonneg (sq_nonneg x) (sq_nonneg b)
    have hx2 : x ^ 2 ≤ x := by rw [pow_two]; exact mul_le_of_le_one_right hx.1.le hx.2
    have h1 : 1 - x + x ^ 2 / b ^ 2 ≤ 1 := by
      have hh := (div_le_self (sq_nonneg x) (one_le_pow₀ hb (n := 2))).trans hx2
      linarith only [hh]
    have hn := Real.log_nonpos (add_nonneg d.le hnum) h1
    have hl := Real.log_le_log d (le_add_of_nonneg_right hnum)
    have hx2₀ : 0 ≤ x / 2 := by positivity [hx.1]
    rw [norm_mul, Real.norm_of_nonneg hx2₀, Real.norm_eq_abs, abs_of_nonpos hn]
    exact (mul_le_of_le_one_left (neg_nonneg.mpr hn) (by linarith only [hx.2])).trans
      (neg_le_neg hl)
  · filter_upwards [QED.TwoLoop.UnitVPLink.ae_ne_one] with x hx₁ hx
    rw [uIoc_of_le zero_le_one] at hx
    have hd := sub_pos.mpr (lt_of_le_of_ne hx.2 hx₁)
    have h := (tendsto_const_div_sq (x ^ 2)).const_add (1 - x)
    rw [add_zero] at h
    exact (h.log hd.ne').const_mul (x / 2)

private theorem ladder_charge_heavy_eq {b : ℝ} (hb : 0 < b) :
    (∫ x in (0 : ℝ)..1, ladderCtBracket b x) + log b / 2 =
      ladderS1 b - ∫ x in (0 : ℝ)..1, x / 2 * log (1 - x + x ^ 2 / b ^ 2) := by
  have h := intervalIntegrable_mul_logMass hb
    (p := fun x => x / 2) (by fun_prop)
  have hc : IntervalIntegrable (fun x : ℝ => x * log b) volume 0 1 :=
    intervalIntegral.intervalIntegrable_id.mul_const _
  have hd : IntervalIntegrable (fun x : ℝ => ladderCtBracket b x) volume 0 1 :=
    intervalIntegrable_ladderCtBracket hb
  have he : (∫ x in (0 : ℝ)..1, x / 2 * log (1 - x + x ^ 2 / b ^ 2)) =
      (∫ x in (0 : ℝ)..1, x / 2 * log (ladderInnerMass 1 b x)) - log b / 2 := by
    have e : (∫ x in (0 : ℝ)..1, x * log b) = log b / 2 := by
      rw [intervalIntegral.integral_mul_const, integral_id]
      norm_num
      ring
    rw [← e, ← intervalIntegral.integral_sub h hc]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    rw [log_mass_eq hb hx]
    ring
  rw [he, ladderS1, intervalIntegral.integral_add h hd]
  ring

/-- The soft-endpoint and heavy-log centered coefficient of the actual charge term. -/
theorem tendsto_ladder_charge_soft_centered {m : ℝ} (hm : 0 < m) :
    Tendsto (fun p : ℝ × ℝ => ladderDeltaOne 1 (p.1 / m) (p.2 / m) -
      (outerSoftJ (p.1 / m) - outerSoftJ (p.2 / m)) + log (p.2 / m) / 2)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (17 / 24)) := by
  let F := 𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℝ)
  have ha : Tendsto (fun p : ℝ × ℝ => p.1 / m) F (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Tendsto (fun p : ℝ × ℝ => p.1) F (𝓝 0) :=
        tendsto_fst.mono_right nhdsWithin_le_nhds
      simpa only [zero_div] using h.div_const m
    · filter_upwards [eventually_regRange one_pos 1] with p hp
      exact div_pos hp.1 hm
  have hb : Tendsto (fun p : ℝ × ℝ => p.2 / m) F atTop :=
    (tendsto_div_const_atTop_of_pos hm).2 tendsto_snd
  have h1 := (tendsto_outerSoftJ_add_integral_ladderCtBracket.comp ha).neg
  have h2 := ((tendsto_ladderS1.sub tendsto_ladder_heavy_log).add tendsto_outerSoftJ_atTop).comp hb
  have h := h1.add h2
  rw [show -(-1 / 3 : ℝ) + (0 - -(3 / 8) + 0) = 17 / 24 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_regRange one_pos 1] with p hp
  dsimp only [Function.comp_def, Pi.neg_apply]
  have hap := div_pos hp.1 hm
  have hbp := div_pos (one_pos.trans hp.2.2) hm
  rw [ladderDeltaOne_eq hap hbp, ← ladder_charge_heavy_eq hbp]
  ring

/-- The photon and its derivative vanish at an argument escaping to infinity. -/
theorem tendsto_vpPhotonT_and_deriv_atTop {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    {s : ℝ × ℝ → ℝ} (hs : Tendsto s (𝓝[>] 0 ×ˢ atTop) atTop) :
    Tendsto (fun p => vpPhotonT 1 (p.1 / m) (p.2 / m) T (s p))
        (𝓝[>] 0 ×ˢ atTop) (𝓝 0) ∧
      Tendsto (fun p => deriv (vpPhotonT 1 (p.1 / m) (p.2 / m) T) (s p))
        (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
  have he := (eventually_regRange one_pos 1).and (hs (Ioi_mem_atTop (0 : ℝ)))
  constructor
  · have h := (tendsto_const_div_sq 1).comp (tendsto_sqrt_atTop.comp hs)
    have h' : Tendsto (fun p => 1 / s p) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
      refine h.congr' ?_
      filter_upwards [he] with p hp
      dsimp only [Function.comp_def]
      rw [Real.sq_sqrt hp.2.le]
    refine squeeze_zero' ?_ ?_ h'
    · filter_upwards [he] with p hp
      exact vpPhotonT_nonneg (div_pos hp.1.1 hm) (div_pos (one_pos.trans hp.1.2.2) hm)
        hT one_pos hp.2.le
    · filter_upwards [he] with p hp
      have hb := vpPhotonT_le_single one_pos (div_pos hp.1.1 hm)
        (div_le_div_of_nonneg_right (hp.1.2.1.le.trans hp.1.2.2.le) hm.le) hT hp.2.le
      rw [one_pow, mul_one] at hb
      exact hb.trans (one_div_le_one_div_of_le hp.2 (le_add_of_nonneg_right hT.le))
  · refine squeeze_zero_norm' ?_ ((tendsto_const_div_sq 3).comp hs)
    filter_upwards [he] with p hp
    have hb := mul_abs_deriv_vpPhotonT_le one_pos (div_pos hp.1.1 hm)
      (div_le_div_of_nonneg_right (hp.1.2.1.le.trans hp.1.2.2.le) hm.le) hT hp.2
    rw [one_pow, mul_one] at hb
    rw [Real.norm_eq_abs]
    calc
      _ ≤ (3 / (s p + T)) / s p := (le_div_iff₀ hp.2).2 (by simpa only [mul_comm] using hb)
      _ ≤ (3 / s p) / s p := div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) hp.2 (le_add_of_nonneg_right hT.le)) hp.2.le
      _ = _ := by rw [div_div]; simp only [Function.comp_apply, pow_two]

/-- Dominated convergence for the two remaining normalized ladder variables. -/
theorem tendsto_setC_iterated_unit_integral {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ} {D E : ℝ → ℝ}
    (hD : IntegrableOn D (Ioo 0 1)) (hE : IntegrableOn E (Ioo 0 1))
    (hM : ∀ᶠ p in l, Measurable (Function.uncurry (f p)))
    (hB : ∀ᶠ p in l, ∀ Y ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ioo (0 : ℝ) 1, ‖f p Y x‖ ≤ D Y + E x)
    (hL : ∀ Y ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun p => f p Y x) l (𝓝 (g Y x))) :
    Tendsto (fun p => ∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, f p Y x) l
      (𝓝 (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, g Y x)) := by
  let C := ∫ x in Ioo (0 : ℝ) 1, E x
  have he (Y : ℝ) : (∫ x in Ioo (0 : ℝ) 1, D Y + E x) = D Y + C := by
    rw [integral_add (integrableOn_const (by simp)) hE, integral_const]
    simp [C]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun Y => D Y + C)
    ?_ ?_ (hD.add (integrableOn_const (by simp))) ?_
  · filter_upwards [hM] with p hp
    exact (hp.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioo (0 : ℝ) 1))).aestronglyMeasurable
  · filter_upwards [hB] with p hp
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with Y hY
    rw [← he Y]
    exact norm_integral_le_of_norm_le ((integrableOn_const (by simp)).add hE) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact hp Y hY x hx)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with Y hY
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun x => D Y + E x)
      ?_ ?_ ((integrableOn_const (by simp)).add hE) ?_
    · filter_upwards [hM] with p hp
      exact (hp.comp measurable_prodMk_left).aestronglyMeasurable
    · filter_upwards [hB] with p hp
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact hp Y hY x hx
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact hL Y hY x hx

private theorem ladder_h_nonneg (la : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    x ≤ ladderInnerMass 1 la x / x := by
  rw [le_div_iff₀ hx.1]
  simp only [ladderInnerMass, one_pow, mul_one, ← sq]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hx.2.le) (sq_nonneg _))

private theorem integrableOn_ladder_inv_square {c : ℝ} (hc : 0 < c) (K : ℝ) :
    IntegrableOn (fun z : ℝ => K / (z + c) ^ 2) (Ioi 0) := by
  have hh : IntegrableOn (fun z : ℝ => K / z ^ 2) (Ioi c) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hc).const_mul K).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (hc.trans hz).le, Real.rpow_natCast, div_eq_mul_inv]
  rw [← show (fun z : ℝ => c + z) ⁻¹' Ioi c = Ioi 0 by ext z; simp]
  simpa only [Function.comp_def, add_comm c] using
    ((measurePreserving_add_left volume c).integrableOn_comp_preimage
      (measurableEmbedding_addLeft c) (s := Ioi c) (f := fun z => K / z ^ 2)).2 hh

/-- The soft-endpoint centered radial remainder for a single spectral photon. -/
noncomputable def ladderInnerLimitResidual (T Y x z : ℝ) : ℝ :=
  let d := 1 - Y
  let c := Y * d
  let P := Y * x * (1 - x) / 2
  let Q := x * (3 * Y - 2) + (1 - x) * (4 * Y - Y ^ 2 - 2) - 2 * c * (1 - x) ^ 2 / x
  let r := c / (z + c)
  let s := (Y ^ 2 + (z + c) * x) / d
  P / d * (8 * r - 9 * r ^ 2) * (1 / (s + T)) -
    P / d ^ 2 * (Q * (1 - r)) * (-(1 / (s + T) ^ 2))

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
  · have hR : Measurable (vpPhotonT 1 (p.1 / m) (p.2 / m) T) := by
      unfold vpPhotonT QED.TwoLoop.UnitVPLink.photonD
      fun_prop
    have hh := measurable_deriv (vpPhotonT 1 (p.1 / m) (p.2 / m) T)
    exact (show Measurable (fun z =>
      ladderInnerRadialRemainder (p.1 / m) (p.2 / m) T (M p) Y x z) from by
      unfold ladderInnerRadialRemainder
      dsimp only
      fun_prop).aestronglyMeasurable
  · filter_upwards [eventually_regRange one_pos 1] with p hp
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    let a := p.1 / m
    let b := p.2 / m
    let R := vpPhotonT 1 a b T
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
    have hR : 0 ≤ R S := vpPhotonT_nonneg ha (ha.trans_le hab) hT one_pos hs.le
    have hB := vpPhotonT_le_single one_pos ha hab hT hs.le
    rw [one_pow, mul_one] at hB
    have hR' : R S ≤ d / ((z + c) * x) := by
      refine hB.trans ((one_div_le_one_div_of_le hl
        (hS.trans (le_add_of_nonneg_right hT.le))).trans_eq ?_)
      rw [one_div_div]
    have hD := mul_abs_deriv_vpPhotonT_le one_pos ha hab hT hs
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
      have hR := tendsto_vpPhotonT_regulators hm hT hs0 hS
      have hD := tendsto_deriv_vpPhotonT_regulators hm hT hs0 hS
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
      obtain ⟨hR, hD⟩ := tendsto_vpPhotonT_and_deriv_atTop hm hT hS
      simpa only [↓reduceIte, ladderInnerRadialRemainder, Function.comp_def,
        mul_zero, sub_zero, d, c, P, Q, r, s, h, M] using
        (hR.const_mul (P / d * (8 * r z - 9 * r z ^ 2))).sub
          (hD.const_mul (P / d ^ 2 * (Q * (1 - r z))))

/-- The integrated radial remainder for the spectral pole, with its soft endpoint. -/
noncomputable def ladderInnerLimitCentered (T Y x : ℝ) : ℝ :=
  (∫ z in Ioi (0 : ℝ), ladderInnerLimitResidual T Y x z) +
    Y ^ 2 * (1 - x) ^ 3 / x / (shellArg 1 Y + T)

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
    have hR : Measurable (vpPhotonT 1 a b T) := by
      unfold vpPhotonT QED.TwoLoop.UnitVPLink.photonD
      fun_prop
    have hD := measurable_deriv (vpPhotonT 1 a b T)
    have hRad : Measurable (fun u : (ℝ × ℝ) × ℝ =>
        ladderInnerRadialRemainder a b T la u.1.1 u.1.2 u.2) := by
      unfold ladderInnerRadialRemainder ladderInnerMass
      dsimp only
      fun_prop
    have hShell : Measurable (fun u : ℝ × ℝ =>
        u.1 ^ 2 * (1 - u.2) ^ 3 / (ladderInnerMass 1 la u.2 / u.2) *
          vpPhotonT 1 a b T (shellArg 1 u.1)) := by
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
    have hPhoton := tendsto_vpPhotonT_regulators hm hT hyS tendsto_const_nhds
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

end QED.ChainProof.SetCRegDisp
