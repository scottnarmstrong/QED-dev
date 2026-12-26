/-
Portions adapted for two insertions from QED/ChainProof/
SetCRegBndLadderFrame.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicPlacements
public import QED.FourLoop.SetOne.CubicCenter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The outer ladder logarithm and its centered remainder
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

private theorem intervalIntegrable_vp_deficit {p q T s b : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T) (hs : 0 < s) (hb : 0 ≤ b) :
    IntervalIntegrable (fun u => (line3 1 p q T s - line3 1 p q T (s + u)) / u)
      volume 0 b := by
  have hR : Measurable (line3 1 p q T) := (measurable_line3 1 p q).comp
    (measurable_const.prodMk measurable_id)
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hb).2
  refine Measure.integrableOn_of_bounded (M := 3 / (s * (s + T))) (by simp)
    (show Measurable (fun u => (line3 1 p q T s - line3 1 p q T (s + u)) / u)
      from by fun_prop).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hu.1, div_le_iff₀ hu.1, abs_sub_comm]
  simpa only [one_pow, mul_one, add_sub_cancel_left] using
    abs_line3_sub_le one_pos hp hpq hT hs (le_add_of_nonneg_right hu.1.le)

/-- At positive regulators the leading outer integral consists of the
endpoint logarithm and an integral with a decaying photon factor. -/
theorem integral_ladderOuterLeading_log {p q T s A B c : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T) (hs : 0 < s)
    (hc : 0 < c) (hA : 0 < A) (hAB : A ≤ B) :
    let R := line3 1 p q T
    let g := fun z => (R (s + A / (z + c)) - R (s + B / (z + c))) / (z + c)
    IntegrableOn g (Ioi 0) ∧
      (∫ z in Ioi (0 : ℝ), g z) =
        R s * Real.log (B / A) - ∫ u in A / c..B / c, R (s + u) / u := by
  intro R g
  have ha := div_pos hA hc
  have hAB' := div_le_div_of_nonneg_right hAB hc.le
  have hb := ha.trans_le hAB'
  obtain ⟨hi, ei⟩ := integral_ladderOuterLeading_eq hc hA hAB
    (intervalIntegrable_vp_deficit hp hpq hT hs hb.le)
  refine ⟨hi, ei.trans ?_⟩
  have hInv : IntervalIntegrable (fun u : ℝ => u⁻¹) volume (A / c) (B / c) := by
    apply ContinuousOn.intervalIntegrable
    exact continuous_id.continuousOn.inv₀ fun x hx =>
      (ha.trans_le ((uIcc_of_le hAB' ▸ hx).1)).ne'
  have hTail : IntervalIntegrable (fun u => R (s + u) / u) volume (A / c) (B / c) := by
    apply ContinuousOn.intervalIntegrable
    have hR : ContinuousOn (fun u => R (s + u)) (uIcc (A / c) (B / c)) := by
      intro u hu
      have hu' : 0 < u := ha.trans_le ((uIcc_of_le hAB' ▸ hu).1)
      exact ((hasDerivAt_line3 one_pos hp (hp.trans_le hpq) hT
        (add_pos hs hu')).continuousAt.comp (continuous_const.add continuous_id).continuousAt
          ).continuousWithinAt
    exact hR.div continuous_id.continuousOn fun u hu =>
      (ha.trans_le ((uIcc_of_le hAB' ▸ hu).1)).ne'
  have e : (B / c) / (A / c) = B / A := by field_simp [hc.ne', hA.ne']
  change (∫ u in A / c..B / c, (R s - R (s + u)) / u) = _
  simp_rw [sub_div]
  have h₀ : IntervalIntegrable (fun u : ℝ => R s / u) volume (A / c) (B / c) := by
    simpa only [div_eq_mul_inv] using hInv.const_mul (R s)
  rw [intervalIntegral.integral_sub h₀ hTail]
  congr 1
  calc
    (∫ u in A / c..B / c, R s / u) = R s * ∫ u in A / c..B / c, u⁻¹ := by
      simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul]
    _ = _ := by rw [integral_inv_of_pos ha hb, e]

theorem integral_ladderOuter_log_coefficient (p q T : ℝ) :
    (∫ Y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
      Y * x ^ 2 / 2 * line3 1 p q T (shellArg 1 x) * (2 * Real.log q)) =
      Real.log q / 2 *
        ∫ x in (0 : ℝ)..1, reg3 T (p ^ 2) (q ^ 2) x := by
  have e (Y x : ℝ) :
      Y * x ^ 2 / 2 * line3 1 p q T (shellArg 1 x) * (2 * Real.log q) =
        Y * (Real.log q * (x ^ 2 * line3 1 p q T (shellArg 1 x))) := by ring
  simp_rw [e, intervalIntegral.integral_const_mul, integral_ladderSoft_coefficient_eq]
  rw [intervalIntegral.integral_mul_const, integral_id]
  ring

private theorem abs_integral_outer_tail_le {p q T s a b : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T) (hs : 0 < s) (ha : 0 < a) (hab : a ≤ b) :
    |∫ u in a..b, line3 1 p q T (s + u) / u| ≤ 1 / (√a * √T) := by
  let R := line3 1 p q T
  let g := fun u : ℝ => u ^ (-(3 / 2) : ℝ) / (2 * √T)
  have hg : IntegrableOn g (Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) ha).div_const _
  have hsub : Ioo a b ⊆ Ioi a := fun _ hu => hu.1
  have heg : (∫ u in Ioi a, g u) = 1 / (√a * √T) := by
    unfold g
    rw [integral_div, integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) ha,
      show -(3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num, Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow]
    ring
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo, ← heg, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hg.mono_set hsub) ?_).trans
    (setIntegral_mono_set hg ?_ hsub.eventuallyLE)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu₀ := ha.trans hu.1
    have hRu := line3_nonneg hp (hp.trans_le hpq) hT one_pos (add_pos hs hu₀).le
    rw [Real.norm_of_nonneg (div_nonneg hRu hu₀.le)]
    have hRu' := line3_le_geom hp hpq hT (add_pos hs hu₀)
    have hS : √u ≤ √(s + u) := Real.sqrt_le_sqrt (le_add_of_nonneg_left hs.le)
    have e : g u = (1 / (2 * √u * √T)) / u := by
      unfold g
      rw [show -(3 / 2 : ℝ) = -(1 + 1 / 2) by norm_num, Real.rpow_neg hu₀.le,
        Real.rpow_add hu₀, Real.rpow_one, ← Real.sqrt_eq_rpow]
      ring
    rw [e]
    refine div_le_div_of_nonneg_right (hRu'.trans ?_) hu₀.le
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h : 0 < u := ha.trans hu
    exact div_nonneg (Real.rpow_nonneg h.le _) (by positivity)

/-- The leading outer slice after subtracting the heavy logarithm,
with an integrable majorant in the compact variables. -/
theorem abs_ladderOuterLeading_centered_slice_le {p q T Y x : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hq1 : 1 ≤ q) (hT : 0 < T)
    (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    let R := line3 1 p q T
    let s := shellArg 1 x
    let c := Y * (1 - Y)
    let A := ladderOuterShift p Y x
    let B := ladderOuterShift q Y x
    |Y * x ^ 2 / 2 * ((∫ z in Ioi (0 : ℝ),
      (R (s + A / (z + c)) - R (s + B / (z + c))) / (z + c)) -
        R s * (2 * Real.log q))| ≤
      (1 - Real.log (1 - Y) - 2 * Real.log Y) / T + 1 / √T := by
  intro R s c A B
  have hpq := hp1.trans hq1
  have hd := sub_pos.mpr hY.2
  have hx' := sub_pos.mpr hx.2
  have hs : 0 < s := by
    simpa only [s, shellArg, QED.TwoLoop.UnitVPLink.photonVar, one_pow, one_mul] using
      div_pos (sq_pos_of_pos hx.1) hx'
  have hc : 0 < c := mul_pos hY.1 hd
  have hA : 0 < A := by
    unfold A ladderOuterShift
    positivity [hY.1, hx.1, hd, hx']
  have hAB : A ≤ B := by
    unfold A B ladderOuterShift
    gcongr
    exact hx.1.le
  rw [(integral_ladderOuterLeading_log hp hpq hT hs hc hA hAB).2]
  have hR := line3_nonneg hp (hp.trans_le hpq) hT one_pos hs.le
  have hR' := line3_le_single one_pos hp hpq hT hs.le
  rw [one_pow, mul_one] at hR'
  let w := Y * x ^ 2 / 2
  let f := ∫ u in A / c..B / c, R (s + u) / u
  let L := Real.log (B / A) - 2 * Real.log q
  let C := 1 - Real.log (1 - Y) - 2 * Real.log Y
  have e : w * (R s * Real.log (B / A) - f - R s * (2 * Real.log q)) =
      w * R s * L - w * f := by dsimp only [L]; ring
  change |w * (R s * Real.log (B / A) - f - R s * (2 * Real.log q))| ≤ C / T + 1 / √T
  rw [e]
  have hw : 0 ≤ w := by positivity [hY.1]
  have hw1 : w ≤ 1 := by
    have h := mul_le_mul hY.2.le (pow_le_one₀ hx.1.le hx.2.le (n := 2))
      (sq_nonneg x) zero_le_one
    dsimp only [w]
    linarith only [h]
  have hL : |L| ≤ C := abs_ladderOuter_log_ratio_le hp1 hp.le hq1 hY hx
  have hk : |w * R s * L| ≤ C / T := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hw hR)]
    have hRT := hR'.trans (one_div_le_one_div_of_le hT (le_add_of_nonneg_left hs.le))
    exact (mul_le_mul ((mul_le_of_le_one_left hR hw1).trans hRT) hL
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hwa : w ≤ √(A / c) := by
    have he : x * Y ≤ A / c := by
      apply (le_div_iff₀ hc).2
      have hcn : x * Y * c ≤ x * Y ^ 2 := by
        dsimp only [c]
        calc
          _ = x * Y ^ 2 * (1 - Y) := by ring
          _ ≤ _ := mul_le_of_le_one_right (by positivity [hx.1]) (sub_le_self _ hY.1.le)
      apply hcn.trans
      unfold A ladderOuterShift
      apply (le_div_iff₀ hx').2
      exact (mul_le_of_le_one_right (by positivity [hx.1] : 0 ≤ x * Y ^ 2)
        (sub_le_self _ hx.1.le)).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hx.1.le)
    have hwxy : w ≤ x * Y := by
      have hx2 : x ^ 2 ≤ x := by
        rw [pow_two]
        exact mul_le_of_le_one_right hx.1.le hx.2.le
      have hl := mul_le_mul_of_nonneg_left hx2 hY.1.le
      dsimp only [w]
      linarith only [hl, show 0 ≤ x * Y by positivity [hY.1, hx.1], mul_comm x Y]
    have hxy0 := mul_nonneg hx.1.le hY.1.le
    have hxy1 : x * Y ≤ 1 := by
      simpa using mul_le_mul hx.2.le hY.2.le hY.1.le zero_le_one
    have hsq : (x * Y) ^ 2 ≤ x * Y := by
      rw [pow_two]; exact mul_le_of_le_one_right hxy0 hxy1
    exact hwxy.trans ((Real.le_sqrt hxy0 (div_nonneg hA.le hc.le)).2 (hsq.trans he))
  have hf : |w * f| ≤ 1 / √T := by
    rw [abs_mul, abs_of_nonneg hw]
    have ht := abs_integral_outer_tail_le hp hpq hT hs (div_pos hA hc)
      (div_le_div_of_nonneg_right hAB hc.le)
    refine (mul_le_mul hwa ht (abs_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
    have hn := (Real.sqrt_pos.2 (div_pos hA hc)).ne'
    field_simp [hn, (Real.sqrt_pos.2 hT).ne']
  exact (abs_sub _ _).trans (add_le_add hk hf)

/-- The centered leading outer integrand after the radial integration. -/
noncomputable def ladderOuterLeadingCentered (p q T Y x : ℝ) : ℝ :=
  let R := line3 1 p q T
  let s := shellArg 1 x
  let c := Y * (1 - Y)
  let A := ladderOuterShift p Y x
  let B := ladderOuterShift q Y x
  Y * x ^ 2 / 2 * ((∫ z in Ioi (0 : ℝ),
    (R (s + A / (z + c)) - R (s + B / (z + c))) / (z + c)) -
      R s * (2 * Real.log q))

private theorem measurable_ladderOuterLeadingCentered (p q T : ℝ) :
    Measurable (Function.uncurry (ladderOuterLeadingCentered p q T)) := by
  have hR : Measurable (line3 1 p q T) :=
    (measurable_line3 1 p q).comp (measurable_const.prodMk measurable_id)
  have hs := measurable_shellArg 1
  have hRad : Measurable (fun u : (ℝ × ℝ) × ℝ =>
      let c := u.1.1 * (1 - u.1.1)
      let s := shellArg 1 u.1.2
      (line3 1 p q T (s + ladderOuterShift p u.1.1 u.1.2 / (u.2 + c)) -
        line3 1 p q T (s + ladderOuterShift q u.1.1 u.1.2 / (u.2 + c))) / (u.2 + c)) := by
    dsimp only [ladderOuterShift]
    fun_prop
  have hInt := (hRad.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioi 0))).measurable
  exact (show Measurable (fun u : ℝ × ℝ => u.1 * u.2 ^ 2 / 2) by fun_prop).mul
    (hInt.sub ((hR.comp (hs.comp measurable_snd)).mul_const _))

/-- The integrated leading outer part, centered by the matching heavy log,
is bounded by `5 / sqrt T`. -/
theorem abs_integral_ladderOuterLeadingCentered_le {p q T : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hq1 : 1 ≤ q) (hT : 1 ≤ T) :
    let f := ladderOuterLeadingCentered p q T
    (∀ Y ∈ Ioo (0 : ℝ) 1, IntegrableOn (f Y) (Ioo 0 1)) ∧
      IntegrableOn (fun Y => ∫ x in Ioo (0 : ℝ) 1, f Y x) (Ioo 0 1) ∧
      |∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, f Y x| ≤ 5 / √T := by
  intro f
  let G := fun Y : ℝ => (1 - Real.log (1 - Y) - 2 * Real.log Y) / T + 1 / √T
  have hT₀ := zero_lt_one.trans_le hT
  have hlog : IntervalIntegrable Real.log volume 0 1 := intervalIntegral.intervalIntegrable_log'
  have hlog' : IntervalIntegrable (fun x : ℝ => Real.log (1 - x)) volume 0 1 := by
    simpa only [sub_self, sub_zero] using hlog.symm.comp_sub_left 1
  have hG : IntegrableOn G (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      ((((intervalIntegrable_const.sub hlog').sub (hlog.const_mul 2)).div_const T).add
        intervalIntegrable_const)
  have eG : (∫ Y in Ioo (0 : ℝ) 1, G Y) = 4 / T + 1 / √T := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    dsimp only [G]
    rw [intervalIntegral.integral_add
      (((intervalIntegrable_const.sub hlog').sub (hlog.const_mul 2)).div_const _)
        intervalIntegrable_const, intervalIntegral.integral_div,
      intervalIntegral.integral_sub (intervalIntegrable_const.sub hlog') (hlog.const_mul 2),
      intervalIntegral.integral_sub intervalIntegrable_const hlog',
      intervalIntegral.integral_comp_sub_left Real.log 1, sub_self, sub_zero,
      intervalIntegral.integral_const_mul, integral_log]
    norm_num
  have hf := measurable_ladderOuterLeadingCentered p q T
  have hb (Y : ℝ) (hY : Y ∈ Ioo (0 : ℝ) 1) :
      ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), ‖f Y x‖ ≤ G Y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs]
    exact abs_ladderOuterLeading_centered_slice_le hp hp1 hq1 hT₀ hY hx
  have hI (Y : ℝ) (hY : Y ∈ Ioo (0 : ℝ) 1) : IntegrableOn (f Y) (Ioo 0 1) :=
    Measure.integrableOn_of_bounded (by simp)
      (hf.comp measurable_prodMk_left).aestronglyMeasurable (hb Y hY)
  have hJ : ∀ᵐ Y ∂volume.restrict (Ioo (0 : ℝ) 1),
      ‖∫ x in Ioo (0 : ℝ) 1, f Y x‖ ≤ G Y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with Y hY
    refine (norm_integral_le_of_norm_le
      (g := fun _ : ℝ => G Y) (integrableOn_const (by simp)) (hb Y hY)).trans_eq ?_
    simp
  refine ⟨hI, hG.mono' (hf.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioo 0 1))).aestronglyMeasurable hJ, ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hG hJ).trans ?_
  rw [eG]
  have hST : √T ≤ T := by
    have h := Real.sqrt_le_sqrt hT
    rw [Real.sqrt_one] at h
    calc √T ≤ √T * √T := le_mul_of_one_le_right (Real.sqrt_nonneg _) h
      _ = T := Real.mul_self_sqrt hT₀.le
  have h4 := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 4 by norm_num) (Real.sqrt_pos.2 hT₀) hST
  linarith only [h4, show (4 : ℝ) / √T + 1 / √T = 5 / √T by ring]

end
end QED.ChainPilot.Cubic
end
