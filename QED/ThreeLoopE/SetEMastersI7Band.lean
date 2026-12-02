/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI7Odds
public import QED.ThreeLoopE.SetEMastersI7ScaleIntegral
import QED.ThreeLoopD.SetDMastersI3FValCoV
import QED.Polylog.ExtraIntegrals

/-!
# The subtracted portion of the dotted I7 moment

At fixed t, the band between the two odds coordinates has measure
-log t. After swapping with the scale variable this becomes a squared
logarithm, giving the second weight-four moment.
-/

public section

open MeasureTheory Set Real
open scoped ENNReal Interval

namespace QED.ThreeLoopE

@[expose] noncomputable def i7BandLow (t z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 - t)⁻¹ * (i7KLower (z / (1 - t))).toReal - (i7KLower z).toReal)

private theorem measurable_i7BandLow : Measurable (Function.uncurry i7BandLow) := by
  unfold i7BandLow Function.uncurry
  exact ENNReal.measurable_ofReal.comp
    (((by fun_prop : Measurable (fun p : ℝ × ℝ => (1 - p.1)⁻¹)).mul
      ((measurable_i7KLower.comp (by fun_prop)).ennreal_toReal)).sub
        (measurable_i7KLower.comp measurable_snd).ennreal_toReal)

private theorem i7BandLow_eq {t z : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hz : 0 < z) :
    i7BandLow t z = ENNReal.ofReal ((1 - t)⁻¹ * i7ScaleK (z / (1 - t)) - i7ScaleK z) := by
  have hh := sub_pos.mpr ht.2
  rw [i7BandLow, i7KLower_eq hz, i7KLower_eq (div_pos hz hh),
    ENNReal.toReal_ofReal (i7ScaleK_nonneg hz),
    ENNReal.toReal_ofReal (i7ScaleK_nonneg (div_pos hz hh))]

/-- A measurable representative of the subtracted part of the scale integral. -/
@[expose] noncomputable def i7MinusLower (t v : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / t) * ENNReal.ofReal (1 / (v * (1 - v))) *
    ∫⁻ z in Ioo (i7Ratio t v) v, i7BandLow t z

private theorem i7_band_inner_measurable :
    Measurable (fun p : ℝ × ℝ => ∫⁻ z in Ioo (i7Ratio p.1 p.2) p.2, i7BandLow p.1 z) := by
  let S : Set ((ℝ × ℝ) × ℝ) :=
    {p | i7Ratio p.1.1 p.1.2 < p.2 ∧ p.2 < p.1.2}
  have hS : MeasurableSet S := by
    exact (measurableSet_lt (by unfold i7Ratio; fun_prop) measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_snd.comp measurable_fst))
  have hm : Measurable (fun p : (ℝ × ℝ) × ℝ => i7BandLow p.1.1 p.2) :=
    measurable_i7BandLow.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have he := Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ)) (hm.indicator hS)
  convert he using 1
  funext p
  rw [← lintegral_indicator measurableSet_Ioo]
  congr 1

theorem measurable_i7MinusLower : Measurable (Function.uncurry i7MinusLower) := by
  unfold i7MinusLower Function.uncurry
  exact ((by fun_prop : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (1 / p.1))).mul
    (by fun_prop)).mul i7_band_inner_measurable

private theorem i7_scale_diff_nonneg {t z : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hz : 0 < z) :
    0 ≤ (1 - t)⁻¹ * i7ScaleK (z / (1 - t)) - i7ScaleK z :=
  sub_nonneg.mpr (i7ScaleK_le_scale hz (sub_pos.mpr ht.2) (by linarith [ht.1]))

theorem i7MinusLower_eq {t v : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    i7MinusLower t v = ENNReal.ofReal (i7ScaleMinus t v) := by
  let X := i7Ratio t v
  have hX := i7Ratio_mem ht hv
  have ht0 := ht.1
  have hv0 := hv.1
  have hv1 := sub_pos.mpr hv.2
  have hh := sub_pos.mpr ht.2
  let g (z : ℝ) := (1 - t)⁻¹ * i7ScaleK (z / (1 - t)) - i7ScaleK z
  have hg : ContinuousOn g (uIcc X v) := by
    unfold g
    apply ContinuousOn.sub
    · refine continuousOn_const.mul (continuousOn_i7ScaleK.comp (by fun_prop) ?_)
      exact fun _ hz => div_pos ((lt_min hX.1 hv0).trans_le hz.1) hh
    · exact continuousOn_i7ScaleK.mono fun _ hz => lt_of_lt_of_le (lt_min hX.1 hv0) hz.1
  have hn : 0 ≤ᵐ[volume.restrict (Ioo X v)] g :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun z hz =>
      i7_scale_diff_nonneg ht (hX.1.trans hz.1)
  unfold i7MinusLower i7ScaleMinus
  rw [setLIntegral_congr_fun measurableSet_Ioo
      (fun z hz => i7BandLow_eq ht (hX.1.trans hz.1)),
    ← ofReal_integral_eq_lintegral_ofReal (hg.intervalIntegrable.1.mono_set Ioo_subset_Ioc_self) hn,
    setIntegral_congr_set (Ioo_ae_eq_Ioc : Ioo X v =ᵐ[volume] Ioc X v),
    ← intervalIntegral.integral_of_le hX.2.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold g
  simp only [div_eq_mul_inv, mul_inv]
  ring

private theorem i7_odds_band {t z : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hz : z ∈ Ioo (0 : ℝ) 1) :
    i7OddsMeasure (Ioo z (z / (t + (1 - t) * z))) = ENNReal.ofReal (-log t) := by
  have ht0 := ht.1
  have hh := sub_pos.mpr ht.2
  have hz0 := hz.1
  have hz1 := sub_pos.mpr hz.2
  let b := z / (t + (1 - t) * z)
  have hd : 0 < t + (1 - t) * z := by positivity
  have hzB : z < b := (lt_div_iff₀ hd).mpr (by nlinarith [mul_pos (mul_pos hz0 hh) hz1])
  have hb : b < 1 := (div_lt_one hd).mpr (by nlinarith [mul_pos ht0 hz1])
  rw [i7OddsMeasure_Ioo hz0 hzB hb, ← log_div (by positivity) (by positivity), ← log_inv]
  congr 2
  have hb1 := sub_pos.mpr hb
  dsimp only [b] at *
  field_simp [hd.ne', hb1.ne']
  ring_nf
  have he : t - t * z ≠ 0 := (by nlinarith [mul_pos ht0 hz1] : 0 < t - t * z).ne'
  field_simp [he]
  ring

private theorem i7_band_fiber {t z : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hz : z ∈ Ioo (0 : ℝ) 1) :
    (∫⁻ v, (Ioo (i7Ratio t v) v).indicator (i7BandLow t) z ∂i7OddsMeasure) =
      ENNReal.ofReal (-log t) * i7BandLow t z := by
  let S := Ioo z (z / (t + (1 - t) * z))
  have he : (∫⁻ v, (Ioo (i7Ratio t v) v).indicator (i7BandLow t) z ∂i7OddsMeasure) =
     ∫⁻ v, S.indicator (fun _ => i7BandLow t z) v ∂i7OddsMeasure := by
    refine lintegral_congr_ae (ae_mem_i7OddsMeasure.mono fun v hv => ?_)
    have hd : 0 < 1 - (1 - t) * v :=
      by nlinarith [mul_pos ht.1 hv.1, hv.2]
    have hd' : 0 < t + (1 - t) * z := by
      have := ht.1
      have := sub_pos.mpr ht.2
      have := hz.1
      positivity
    have hh : i7Ratio t v < z ↔ v < z / (t + (1 - t) * z) := by
      unfold i7Ratio
      rw [div_lt_iff₀ hd, lt_div_iff₀ hd']
      constructor <;> intro H <;> linarith only [H]
    simp only [S, Set.indicator, mem_Ioo, hh, and_comm]
  rw [he, lintegral_indicator measurableSet_Ioo, lintegral_const, Measure.restrict_apply_univ]
  rw [i7_odds_band ht hz, mul_comm]

private theorem i7_band_swap {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (∫⁻ v, (∫⁻ z in Ioo (i7Ratio t v) v, i7BandLow t z) ∂i7OddsMeasure) =
      ENNReal.ofReal (-log t) * ∫⁻ z in Ioo 0 1, i7BandLow t z := by
  let _ := sigmaFinite_i7OddsMeasure
  have hm : Measurable (Function.uncurry (fun v z =>
      (Ioo (i7Ratio t v) v).indicator (i7BandLow t) z)) := by
    exact ((measurable_i7BandLow.comp (measurable_const.prodMk measurable_snd)).indicator
      ((measurableSet_lt (by unfold i7Ratio; fun_prop) measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst)))
  have htmeas : Measurable (i7BandLow t) :=
    measurable_i7BandLow.comp (measurable_const.prodMk measurable_id)
  calc
    _ = ∫⁻ v, (∫⁻ z in Ioo 0 1,
        (Ioo (i7Ratio t v) v).indicator (i7BandLow t) z) ∂i7OddsMeasure := by
      refine lintegral_congr_ae (ae_mem_i7OddsMeasure.mono fun v hv => ?_)
      dsimp only
      rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr (Ioo_subset_Ioo (i7Ratio_mem ht hv).1.le hv.2.le)]
    _ = ∫⁻ z in Ioo 0 1, ∫⁻ v, (Ioo (i7Ratio t v) v).indicator (i7BandLow t) z ∂i7OddsMeasure :=
      lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
      rw [← lintegral_const_mul _ htmeas]
      exact setLIntegral_congr_fun measurableSet_Ioo fun _ hz => i7_band_fiber ht hz

private theorem i7ScaleK_integrable_unit : IntervalIntegrable i7ScaleK volume 0 1 := by
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
  have hs : IntegrableOn (fun x => i7UnitK x ^ 2) (Ioo 0 1) :=
    integral_i7UnitK_sq.1.1.mono_set Ioo_subset_Ioc_self
  have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 1) :=
    (continuous_const.intervalIntegrable (a := 0) (b := 1)).1.mono_set Ioo_subset_Ioc_self
  have hK : ContinuousOn i7ScaleK (Ioo (0 : ℝ) 1) :=
    continuousOn_i7ScaleK.mono Ioo_subset_Ioi_self
  refine (hc.add hs).mono' (hK.aestronglyMeasurable measurableSet_Ioo) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun z hz => ?_
  change ‖i7ScaleK z‖ ≤ 1 + i7UnitK z ^ 2
  rw [Real.norm_eq_abs, abs_of_nonneg (i7ScaleK_nonneg hz.1), i7ScaleK_eq_unit hz]
  nlinarith [sq_nonneg (i7UnitK z - 1)]

private theorem i7_band_integral_at_t {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (∫⁻ z in Ioo 0 1, i7BandLow t z) = ∫⁻ z in Ioo 1 (1 / (1 - t)), i7KLower z := by
  let h := 1 - t
  have hh : 0 < h := sub_pos.mpr ht.2
  have hhi : 1 < 1 / h := (one_lt_div hh).2 (by dsimp only [h]; linarith [ht.1])
  have hi : IntervalIntegrable i7ScaleK volume 1 (1 / h) :=
    (continuousOn_i7ScaleK.mono fun _ hz =>
      (lt_min zero_lt_one (one_div_pos.mpr hh)).trans_le hz.1).intervalIntegrable
  have hi0 := i7ScaleK_integrable_unit
  have hi1 := hi0.trans hi
  have hiS0 := hi1.comp_mul_left (c := h⁻¹)
  have hiS : IntervalIntegrable (fun z => i7ScaleK (z / h)) volume 0 1 := by
    have he : (1 / h) / h⁻¹ = 1 := by rw [one_div, div_self (inv_ne_zero hh.ne')]
    rw [zero_div, he] at hiS0
    simpa only [div_eq_mul_inv, mul_comm h⁻¹] using hiS0
  let f (z : ℝ) := h⁻¹ * i7ScaleK (z / h) - i7ScaleK z
  have hf : IntervalIntegrable f volume 0 1 := (hiS.const_mul _).sub hi0
  have hfn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun z hz => i7_scale_diff_nonneg ht hz.1
  have hkn : 0 ≤ᵐ[volume.restrict (Ioo (1 : ℝ) (1 / h))] i7ScaleK :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun _ hz => i7ScaleK_nonneg (zero_lt_one.trans hz.1)
  have eL : (∫⁻ z in Ioo 0 1, i7BandLow t z) = ENNReal.ofReal (∫ z in 0..1, f z) := by
    rw [setLIntegral_congr_fun measurableSet_Ioo (fun z hz => i7BandLow_eq ht hz.1),
      ← ofReal_integral_eq_lintegral_ofReal (hf.1.mono_set Ioo_subset_Ioc_self) hfn,
      setIntegral_congr_set (Ioo_ae_eq_Ioc : Ioo (0 : ℝ) 1 =ᵐ[volume] Ioc 0 1),
      ← intervalIntegral.integral_of_le zero_le_one]
  have eR : (∫⁻ z in Ioo 1 (1 / h), i7KLower z) =
      ENNReal.ofReal (∫ z in 1..1 / h, i7ScaleK z) := by
    rw [setLIntegral_congr_fun measurableSet_Ioo
      (fun z hz => i7KLower_eq (zero_lt_one.trans hz.1)),
      ← ofReal_integral_eq_lintegral_ofReal (hi.1.mono_set Ioo_subset_Ioc_self) hkn,
      setIntegral_congr_set (Ioo_ae_eq_Ioc : Ioo (1 : ℝ) (1 / h) =ᵐ[volume] Ioc 1 (1 / h)),
      ← intervalIntegral.integral_of_le hhi.le]
  rw [eL, eR]
  congr 1
  unfold f
  rw [intervalIntegral.integral_sub (hiS.const_mul _) hi0, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div i7ScaleK hh.ne', smul_eq_mul, zero_div,
    inv_mul_cancel_left₀ hh.ne', ← intervalIntegral.integral_add_adjacent_intervals hi0 hi]
  ring

private theorem i7_band_outer_transform {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (∫⁻ v in Ioo 0 1, i7MinusLower t v) =
      ENNReal.ofReal (-log t / t) * ∫⁻ z in Ioo 1 (1 / (1 - t)), i7KLower z := by
  let g (v : ℝ) := ∫⁻ z in Ioo (i7Ratio t v) v, i7BandLow t z
  have hg : Measurable g := i7_band_inner_measurable.comp (measurable_const.prodMk measurable_id)
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (1 / (x * (1 - x)))) := by fun_prop
  have hprod : Measurable (fun v => ENNReal.ofReal (1 / (v * (1 - v))) * g v) := hm.mul hg
  have he : (∫⁻ v in Ioo 0 1, i7MinusLower t v) =
      ENNReal.ofReal (1 / t) * ∫⁻ v, g v ∂i7OddsMeasure := by
    unfold i7OddsMeasure
    rw [lintegral_withDensity_eq_lintegral_mul _ hm hg]
    simp only [Pi.mul_apply]
    rw [← lintegral_const_mul _ hprod]
    refine setLIntegral_congr_fun measurableSet_Ioo fun _ _ => ?_
    unfold i7MinusLower g
    simp only [mul_assoc]
  rw [he, i7_band_swap ht, i7_band_integral_at_t ht, ← mul_assoc,
    ← ENNReal.ofReal_mul (one_div_nonneg.mpr ht.1.le)]
  simp only [div_eq_mul_inv, one_mul, mul_comm t⁻¹]

private theorem i7_band_log_primitive {z : ℝ} (hz : 1 < z) :
    (∫⁻ t in Ioo (1 - 1 / z) 1, ENNReal.ofReal (-log t / t)) =
      ENNReal.ofReal (log (1 - 1 / z) ^ 2 / 2) := by
  let a := 1 - 1 / z
  have hz0 : 0 < z := zero_lt_one.trans hz
  have ha : 0 < a := sub_pos.mpr ((div_lt_one hz0).mpr hz)
  have ha1 : a < 1 := sub_lt_self _ (one_div_pos.mpr hz0)
  let f (t : ℝ) := -log t / t
  have hp (t : ℝ) (ht : t ∈ uIcc a 1) : 0 < t := by
    rw [uIcc_of_le ha1.le] at ht
    exact ha.trans_le ht.1
  have hc : ContinuousOn f (uIcc a 1) :=
    ((continuousOn_log.mono fun t ht => (hp t ht).ne').neg).div
      continuousOn_id (fun t ht => (hp t ht).ne')
  have hf : IntegrableOn f (Ioo a 1) := hc.intervalIntegrable.1.mono_set Ioo_subset_Ioc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioo a 1)] f := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_
    have ht0 : 0 < t := ha.trans ht.1
    exact div_nonneg (neg_nonneg.mpr (log_nonpos ht0.le ht.2.le)) ht0.le
  have hd (t : ℝ) (ht : t ∈ uIcc a 1) :
      HasDerivAt (fun t : ℝ => -(log t ^ 2 / 2)) (f t) t := by
    refine (((hasDerivAt_log (hp t ht).ne').pow 2).div_const 2).neg.congr_deriv ?_
    unfold f
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  change (∫⁻ t in Ioo a 1, ENNReal.ofReal (f t)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hf hn,
    setIntegral_congr_set (Ioo_ae_eq_Ioc : Ioo a 1 =ᵐ[volume] Ioc a 1),
    ← intervalIntegral.integral_of_le ha1.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp [a]

private theorem i7Band_invert :
    (∫⁻ z in Ioi 1, ENNReal.ofReal (log (1 - 1 / z) ^ 2 / 2) * i7KLower z) =
      ∫⁻ x in Ioo 0 1, ENNReal.ofReal (i7WeightFourB (1 - x) / 2) := by
  let g (z : ℝ) := ENNReal.ofReal (log (1 - 1 / z) ^ 2 / 2) * i7KLower z
  have he : (∫⁻ z in Ioi 1, g z) = ∫⁻ z in Ioi 0, (Ioi (1 : ℝ)).indicator g z := by
    rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi zero_le_one)]
  change (∫⁻ z in Ioi 1, g z) = _
  rw [he, QED.ThreeLoopD.i3V_lintegral_inv one_pos]
  have hI : (∫⁻ x in Ioo 0 1, ENNReal.ofReal (i7WeightFourB (1 - x) / 2)) =
      ∫⁻ x in Ioi 0, (Iio (1 : ℝ)).indicator
        (fun x => ENNReal.ofReal (i7WeightFourB (1 - x) / 2)) x := by
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi]
  rw [hI]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : 0 < x := hx
  have heq : 1 < 1 / x ↔ x < 1 := one_lt_div hx0
  by_cases hx1 : x < 1
  · rw [indicator_of_mem (show (1 / x : ℝ) ∈ Ioi 1 from heq.mpr hx1),
      indicator_of_mem (show x ∈ Iio (1 : ℝ) from hx1)]
    unfold g
    rw [i7KLower_eq (one_div_pos.mpr hx0), i7ScaleK_inv_eq ⟨hx0, hx1⟩,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold i7WeightFourB
    rw [show (1 : ℝ) / (1 / x) = x by field_simp, sub_sub_cancel]
    ring
  · rw [indicator_of_notMem (show (1 / x : ℝ) ∉ Ioi 1 from fun h => hx1 (heq.mp h)),
      indicator_of_notMem (show x ∉ Iio (1 : ℝ) from hx1), mul_zero]

private theorem i7_band_terminal :
    (∫⁻ x in Ioo 0 1, ENNReal.ofReal (i7WeightFourB (1 - x) / 2)) =
      ENNReal.ofReal (π ^ 4 / 45) := by
  obtain ⟨hi, hv⟩ := integral_i7WeightFourB
  have hi' : IntervalIntegrable (fun x => i7WeightFourB (1 - x) / 2) volume 0 1 := by
    have := (hi.comp_sub_left 1).symm.div_const 2
    simpa only [sub_zero, sub_self] using this
  have hn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun x => i7WeightFourB (1 - x) / 2) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => ?_
    have h : 0 ≤ π ^ 2 / 6 - QED.Polylog.Li₂ (1 - x) := sub_nonneg.mpr
      (QED.Polylog.Li₂_le_pi_sq_div_six ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    change 0 ≤ i7WeightFourB (1 - x) / 2
    unfold i7WeightFourB
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal (hi'.1.mono_set Ioo_subset_Ioc_self) hn,
    setIntegral_congr_set (Ioo_ae_eq_Ioc : Ioo (0 : ℝ) 1 =ᵐ[volume] Ioc 0 1),
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_div]
  have h := intervalIntegral.integral_comp_sub_left i7WeightFourB (a := 0) (b := 1) 1
  norm_num only [sub_zero, sub_self] at h
  rw [h, hv]
  congr 1
  ring

/-- The subtracted part is half of the second weight-four moment. -/
theorem lintegral_i7MinusLower :
    (∫⁻ t in Ioo 0 1, ∫⁻ v in Ioo 0 1, i7MinusLower t v) = ENNReal.ofReal (π ^ 4 / 45) := by
  let g (t : ℝ) := ENNReal.ofReal (-log t / t)
  let f (t z : ℝ) := (Iio (1 / (1 - t))).indicator (fun z => g t * i7KLower z) z
  have hf : Measurable (Function.uncurry f) := by
    unfold f g Function.uncurry
    exact (((by fun_prop : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (-log p.1 / p.1))).mul
      (measurable_i7KLower.comp measurable_snd)).indicator
      (measurableSet_lt measurable_snd (by fun_prop)))
  calc
    _ = ∫⁻ t in Ioo 0 1, ∫⁻ z in Ioi 1, f t z := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      rw [i7_band_outer_transform ht]
      unfold f
      rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        Iio_inter_Ioi, lintegral_const_mul _ measurable_i7KLower]
    _ = ∫⁻ z in Ioi 1, ∫⁻ t in Ioo 0 1, f t z := lintegral_lintegral_swap hf.aemeasurable
    _ = ∫⁻ z in Ioi 1, ENNReal.ofReal (log (1 - 1 / z) ^ 2 / 2) * i7KLower z := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
      let a := 1 - 1 / z
      have hz1 : 1 < z := hz
      have hz0 : 0 < z := zero_lt_one.trans hz1
      have ha : 0 < a := sub_pos.mpr ((div_lt_one hz0).mpr hz1)
      have he : (∫⁻ t in Ioo 0 1, f t z) =
          ∫⁻ t in Ioo 0 1, (Ioi a).indicator (fun t => g t * i7KLower z) t := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        have hh := sub_pos.mpr ht.2
        have hiff : z < 1 / (1 - t) ↔ a < t := by
          rw [lt_div_iff₀ hh]
          dsimp only [a]
          constructor
          · intro h
            have := (lt_div_iff₀ hz0).2 (show (1 - t) * z < 1 by linarith)
            linarith
          · intro h
            have := (lt_div_iff₀ hz0).1 (show 1 - t < 1 / z by linarith)
            linarith
        simp only [f, Set.indicator, mem_Ioi, mem_Iio, hiff]
      rw [he, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        Ioi_inter_Ioo, max_eq_left ha.le,
        lintegral_mul_const _ (by unfold g; fun_prop), i7_band_log_primitive hz1]
    _ = _ := i7Band_invert.trans i7_band_terminal

end QED.ThreeLoopE
