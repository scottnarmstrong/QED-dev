/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI7Odds
public import QED.ThreeLoopE.SetEMastersI7ScaleIntegral

/-!
# The positive portion of the dotted I7 moment

The last two ratios lie in a triangle. Symmetrizing the triangle gives
a product-measure slice and a square of the one-dimensional scale kernel.
-/

public section

open MeasureTheory Set Real
open scoped ENNReal Interval

namespace QED.ThreeLoopE

private noncomputable def i7AreaDensity (x y z : ℝ) : ℝ≥0∞ :=
  if x * y < z ∧ z < min x y then i7KLower z else 0

private theorem i7AreaDensity_measurable :
    Measurable (fun p : (ℝ × ℝ) × ℝ => i7AreaDensity p.1.1 p.1.2 p.2) := by
  unfold i7AreaDensity
  apply Measurable.ite
  · exact (measurableSet_lt
      ((measurable_fst.comp measurable_fst).mul (measurable_snd.comp measurable_fst))
      measurable_snd).inter
      (measurableSet_lt measurable_snd
        ((measurable_fst.comp measurable_fst).min (measurable_snd.comp measurable_fst)))
  · exact measurable_i7KLower.comp measurable_snd
  · exact measurable_const

private theorem i7AreaDensity_symm (x y z : ℝ) : i7AreaDensity x y z = i7AreaDensity y x z := by
  simp only [i7AreaDensity, mul_comm x y, min_comm x y]

private theorem i7_area_fiber {x z : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (∫⁻ y, i7AreaDensity x y z ∂i7OddsMeasure) =
      (Ioo z 1).indicator (fun x => i7KLower z * i7OddsMeasure (Ioo z (z / x))) x := by
  by_cases hxz : z < x
  · rw [indicator_of_mem (show x ∈ Ioo z 1 from ⟨hxz, hx.2⟩)]
    have he (y : ℝ) : i7AreaDensity x y z = (Ioo z (z / x)).indicator (fun _ => i7KLower z) y := by
      unfold i7AreaDensity
      have hh : x * y < z ↔ y < z / x := by rw [lt_div_iff₀ hx.1, mul_comm]
      simp only [hh, lt_min_iff, hxz, true_and, indicator, mem_Ioo, and_comm]
    simp_rw [he]
    rw [lintegral_indicator measurableSet_Ioo, lintegral_const, Measure.restrict_apply_univ]
  · have hh (y : ℝ) : i7AreaDensity x y z = 0 := by
      have : ¬(x * y < z ∧ z < min x y) :=
        fun h => hxz (h.2.trans_le (min_le_left _ _))
      simp only [i7AreaDensity, this, ite_false]
    simp_rw [hh]
    rw [lintegral_zero, indicator_of_notMem (fun h => hxz h.1)]

private theorem i7_area_fibers {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    (∫⁻ x, ∫⁻ y, i7AreaDensity x y z ∂i7OddsMeasure ∂i7OddsMeasure) = i7KLower z ^ 2 := by
  calc
    _ = ∫⁻ x in Ioo z 1, i7KLower z * i7OddsMeasure (Ioo z (z / x)) ∂i7OddsMeasure := by
      rw [← lintegral_indicator measurableSet_Ioo]
      exact lintegral_congr_ae (ae_mem_i7OddsMeasure.mono fun _ hx => i7_area_fiber hx)
    _ = _ := by
      have hM : Measurable (fun x => i7OddsMeasure (Ioo z (z / x))) := by
        have hI : MeasurableSet {p : ℝ × ℝ | z < p.2 ∧ p.2 < z / p.1} :=
          (measurableSet_lt measurable_const measurable_snd).inter
            (measurableSet_lt measurable_snd (by fun_prop))
        let _ := sigmaFinite_i7OddsMeasure
        exact measurable_measure_prodMk_left hI
      rw [lintegral_const_mul _ hM, i7Odds_rectangle hz, pow_two]

private noncomputable def i7AreaPair (x y : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in Ioo 0 1, i7AreaDensity x y z

private theorem i7AreaPair_measurable : Measurable (Function.uncurry i7AreaPair) :=
  i7AreaDensity_measurable.lintegral_prod_right'

private theorem i7AreaPair_symm (x y : ℝ) : i7AreaPair x y = i7AreaPair y x := by
  unfold i7AreaPair
  simp only [i7AreaDensity_symm x y]

private theorem i7_area_pair_value {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1)
    (hxy : y < x) :
    i7AreaPair x y = ∫⁻ z in Ioo (x * y) y, i7KLower z := by
  unfold i7AreaPair
  have he (z : ℝ) : i7AreaDensity x y z = (Ioo (x * y) y).indicator i7KLower z := by
    simp only [i7AreaDensity, min_eq_right hxy.le, indicator, mem_Ioo]
  simp_rw [he, lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (Ioo_subset_Ioo (mul_nonneg hx.1.le hy.1.le) hy.2.le)]

private theorem i7_area_full :
    (∫⁻ x, ∫⁻ y, i7AreaPair x y ∂i7OddsMeasure ∂i7OddsMeasure) =
      ENNReal.ofReal (8 * π ^ 4 / 45) := by
  let _ := sigmaFinite_i7OddsMeasure
  have hm : Measurable (Function.uncurry (fun (p : ℝ × ℝ) z => i7AreaDensity p.1 p.2 z)) :=
    i7AreaDensity_measurable
  have hm' (z : ℝ) : Measurable (Function.uncurry (fun x y => i7AreaDensity x y z)) := by
    exact hm.comp (measurable_id.prodMk measurable_const)
  calc
    _ = ∫⁻ p, i7AreaPair p.1 p.2 ∂i7OddsMeasure.prod i7OddsMeasure :=
      lintegral_lintegral i7AreaPair_measurable.aemeasurable
    _ = ∫⁻ z in Ioo 0 1, ∫⁻ p, i7AreaDensity p.1 p.2 z ∂i7OddsMeasure.prod i7OddsMeasure :=
      lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ z in Ioo 0 1, i7KLower z ^ 2 := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
      have h := lintegral_prod (μ := i7OddsMeasure) (ν := i7OddsMeasure)
        (fun p : ℝ × ℝ => i7AreaDensity p.1 p.2 z) (hm' z).aemeasurable
      exact h.trans (i7_area_fibers hz)
    _ = _ := by
      obtain ⟨hi, hv⟩ := integral_i7UnitK_sq
      have he : (∫⁻ z in Ioo 0 1, i7KLower z ^ 2) =
          ∫⁻ z in Ioo 0 1, ENNReal.ofReal (i7UnitK z ^ 2) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
        rw [i7KLower_eq hz.1, ← ENNReal.ofReal_pow (i7ScaleK_nonneg hz.1), i7ScaleK_eq_unit hz]
      rw [he, ← ofReal_integral_eq_lintegral_ofReal (hi.1.mono_set Ioo_subset_Ioc_self)
        (ae_of_all _ fun z => sq_nonneg (i7UnitK z)), setIntegral_congr_set
        (Ioo_ae_eq_Ioc : Ioo (0 : ℝ) 1 =ᵐ[volume] Ioc 0 1),
        ← intervalIntegral.integral_of_le zero_le_one, hv]

private noncomputable def i7AreaHalf (x y : ℝ) : ℝ≥0∞ :=
  if y < x then i7AreaPair x y else 0

private theorem i7AreaHalf_measurable : Measurable (Function.uncurry i7AreaHalf) := by
  unfold i7AreaHalf Function.uncurry
  exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
    i7AreaPair_measurable measurable_const

/-- The area of the ordered triangle is half of the full area. -/
theorem i7_area_half :
    (∫⁻ x, ∫⁻ y in Ioo 0 x, (∫⁻ z in Ioo (x * y) y, i7KLower z) ∂i7OddsMeasure ∂i7OddsMeasure) =
      ENNReal.ofReal (4 * π ^ 4 / 45) := by
  let _ := sigmaFinite_i7OddsMeasure
  let μ := i7OddsMeasure.prod i7OddsMeasure
  let A := ∫⁻ p, i7AreaHalf p.1 p.2 ∂μ
  have hsymm : (∫⁻ p : ℝ × ℝ, i7AreaHalf p.2 p.1 ∂μ) = A :=
    lintegral_prod_swap (μ := i7OddsMeasure) (ν := i7OddsMeasure) (Function.uncurry i7AreaHalf)
  have hae : (fun p : ℝ × ℝ => i7AreaPair p.1 p.2) =ᵐ[μ]
      fun p => i7AreaHalf p.1 p.2 + i7AreaHalf p.2 p.1 := by
    change ∀ᵐ p : ℝ × ℝ ∂i7OddsMeasure.prod i7OddsMeasure,
      i7AreaPair p.1 p.2 = i7AreaHalf p.1 p.2 + i7AreaHalf p.2 p.1
    rw [Measure.ae_prod_iff_ae_ae]
    · refine ae_of_all _ fun x => (ae_ne_i7OddsMeasure x).mono fun y hy => ?_
      rcases lt_or_gt_of_ne hy with hh | hh
      · simp [i7AreaHalf, hh, not_lt_of_ge hh.le]
      · simp [i7AreaHalf, hh, not_lt_of_ge hh.le, i7AreaPair_symm x y]
    · exact measurableSet_eq_fun i7AreaPair_measurable
        (i7AreaHalf_measurable.add (i7AreaHalf_measurable.comp measurable_swap))
  have hA : A + A = ENNReal.ofReal (8 * π ^ 4 / 45) := by
    rw [← i7_area_full, lintegral_lintegral i7AreaPair_measurable.aemeasurable,
      lintegral_congr_ae hae, lintegral_add_left (f := fun p : ℝ × ℝ => i7AreaHalf p.1 p.2)
        i7AreaHalf_measurable, hsymm]
  have hA' : A = ENNReal.ofReal (4 * π ^ 4 / 45) := by
    have h2 : (2 : ℝ≥0∞) * A = 2 * ENNReal.ofReal (4 * π ^ 4 / 45) := by
      rw [two_mul, hA, ← ENNReal.ofReal_ofNat (n := 2),
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    have hc : (2 : ℝ≥0∞)⁻¹ * 2 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by simp)
    simpa only [← mul_assoc, hc, one_mul] using congrArg (fun x => (2 : ℝ≥0∞)⁻¹ * x) h2
  rw [← hA', show A = (∫⁻ x, ∫⁻ y, i7AreaHalf x y ∂i7OddsMeasure ∂i7OddsMeasure) from
    (lintegral_lintegral i7AreaHalf_measurable.aemeasurable).symm]
  refine lintegral_congr_ae (ae_mem_i7OddsMeasure.mono fun x hx => ?_)
  dsimp only
  rw [← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr_ae (ae_mem_i7OddsMeasure.mono fun y hy => ?_)
  by_cases h : y < x
  · rw [indicator_of_mem (show y ∈ Ioo 0 x from ⟨hy.1, h⟩)]
    simpa [i7AreaHalf, h] using (i7_area_pair_value hx hy h).symm
  · rw [indicator_of_notMem (fun hy' => h hy'.2)]
    simp [i7AreaHalf, h]

private theorem i7_lintegral_ratio {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    (∫⁻ t in Ioo 0 1, ENNReal.ofReal (1 / t) * g (i7Ratio t v)) =
      ∫⁻ x in Ioo 0 v, g x ∂i7OddsMeasure := by
  let k := (1 - v) / v
  let f (t : ℝ) := ENNReal.ofReal (1 / t) * g (i7Ratio t v)
  have hk : 0 < k := div_pos (sub_pos.mpr hv.2) hv.1
  have he : (∫⁻ t in Ioo 0 1, f t) = ∫⁻ t in Ioi 0, (Iio (1 : ℝ)).indicator f t := by
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi]
  change (∫⁻ t in Ioo 0 1, f t) = _
  rw [he, i7_lintegral_odds hk]
  unfold i7OddsMeasure
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (1 / (x * (1 - x)))) := by fun_prop
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hm hg measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (Ioo_subset_Ioo (show (0 : ℝ) ≤ 0 from le_rfl) hv.2.le)]
  have he' : (∫⁻ x in Ioo 0 1, (Ioo 0 v).indicator
      (fun x => ENNReal.ofReal (1 / (x * (1 - x))) * g x) x) =
      ∫⁻ x in Ioo 0 v, ENNReal.ofReal (1 / (x * (1 - x))) * g x := by
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo le_rfl hv.2.le)]
  simp only [Pi.mul_apply]
  rw [← he']
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have hx0 := hx.1
  have hx1 := sub_pos.mpr hx.2
  have hv0 := hv.1
  have hv1 := sub_pos.mpr hv.2
  let t := k * x / (1 - x)
  have ht : 0 < t := by dsimp only [t]; positivity
  have hlt : t < 1 ↔ x < v := by
    dsimp only [t, k]
    rw [div_lt_one hx1]
    constructor <;> intro H
    · have h := (div_mul_eq_mul_div (1 - v) v x) ▸ H
      have hh := (div_lt_iff₀ hv0).1 h
      linarith
    · rw [div_mul_eq_mul_div, div_lt_iff₀ hv0]
      linarith
  change ENNReal.ofReal (k / (1 - x) ^ 2) * (Iio (1 : ℝ)).indicator f t =
    (Ioo 0 v).indicator (fun x => ENNReal.ofReal (1 / (x * (1 - x))) * g x) x
  by_cases h : x < v
  · rw [indicator_of_mem (show t ∈ Iio (1 : ℝ) from hlt.mpr h),
      indicator_of_mem (show x ∈ Ioo 0 v from ⟨hx0, h⟩)]
    have htv : i7Ratio t v = x := by
      unfold i7Ratio
      have hh : 0 < 1 - (1 - t) * v := by nlinarith [mul_pos hv0 ht]
      apply (div_eq_iff hh.ne').2
      dsimp only [t, k]
      field_simp
      ring
    have hc : k / (1 - x) ^ 2 * (1 / t) = 1 / (x * (1 - x)) := by
      dsimp only [t]
      field_simp
    unfold f
    rw [htv, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hc]
  · rw [indicator_of_notMem (show t ∉ Iio (1 : ℝ) from fun ht' => h (hlt.mp ht')),
      indicator_of_notMem (fun hx' => h hx'.2), mul_zero]

/-- A measurable representative of the positive portion of the scale integral. -/
@[expose] noncomputable def i7PlusLower (t v : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / t) * ENNReal.ofReal (1 / (v * (1 - v))) *
    ∫⁻ z in Ioo (v * i7Ratio t v) (i7Ratio t v), i7KLower z

private theorem i7_jPlus_measurable :
    Measurable (fun p : ℝ × ℝ =>
      ∫⁻ z in Ioo (p.2 * i7Ratio p.1 p.2) (i7Ratio p.1 p.2), i7KLower z) := by
  let S : Set ((ℝ × ℝ) × ℝ) :=
    {p | p.1.2 * i7Ratio p.1.1 p.1.2 < p.2 ∧ p.2 < i7Ratio p.1.1 p.1.2}
  have hs : MeasurableSet S := by
    unfold S
    apply MeasurableSet.inter
    · exact measurableSet_lt (by unfold i7Ratio; fun_prop) measurable_snd
    · exact measurableSet_lt measurable_snd (by unfold i7Ratio; fun_prop)
  have hm := (measurable_i7KLower.comp measurable_snd).indicator hs
  have hv := Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ)) hm
  convert hv using 1
  funext p
  rw [← lintegral_indicator measurableSet_Ioo]
  congr 1

theorem measurable_i7PlusLower : Measurable (Function.uncurry i7PlusLower) := by
  unfold i7PlusLower Function.uncurry
  exact ((by fun_prop : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (1 / p.1))).mul
    (by fun_prop)).mul i7_jPlus_measurable

theorem i7PlusLower_eq {t v : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    i7PlusLower t v = ENNReal.ofReal (i7ScalePlus t v) := by
  let X := i7Ratio t v
  have hX := i7Ratio_mem ht hv
  have hX0 : 0 < X := hX.1
  have hv0 := hv.1
  have ht0 := ht.1
  have hv1 := sub_pos.mpr hv.2
  have hab : v * X < X := mul_lt_of_lt_one_left hX0 hv.2
  have hI : IntervalIntegrable i7ScaleK volume (v * X) X :=
    (continuousOn_i7ScaleK.mono fun _ hz =>
      (lt_min (mul_pos hv0 hX0) hX0).trans_le hz.1).intervalIntegrable
  have hn : 0 ≤ᵐ[volume.restrict (Ioo (v * X) X)] i7ScaleK :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun z hz => i7ScaleK_nonneg
      ((mul_pos hv0 hX0).trans hz.1)
  unfold i7PlusLower i7ScalePlus
  rw [setLIntegral_congr_fun measurableSet_Ioo
      (fun z hz => i7KLower_eq ((mul_pos hv0 hX0).trans hz.1)),
    ← ofReal_integral_eq_lintegral_ofReal (hI.1.mono_set Ioo_subset_Ioc_self) hn,
    setIntegral_congr_set (Ioo_ae_eq_Ioc : Ioo (v * X) X =ᵐ[volume] Ioc (v * X) X),
    ← intervalIntegral.integral_of_le hab.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The positive part is one half of the square moment. -/
theorem lintegral_i7PlusLower :
    (∫⁻ t in Ioo 0 1, ∫⁻ v in Ioo 0 1, i7PlusLower t v) = ENNReal.ofReal (4 * π ^ 4 / 45) := by
  rw [lintegral_lintegral_swap measurable_i7PlusLower.aemeasurable, ← i7_area_half]
  calc
    _ = ∫⁻ v in Ioo 0 1, ENNReal.ofReal (1 / (v * (1 - v))) *
        (∫⁻ x in Ioo 0 v, (∫⁻ z in Ioo (v * x) x, i7KLower z) ∂i7OddsMeasure) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
      let g (x : ℝ) := ∫⁻ z in Ioo (v * x) x, i7KLower z
      have hg : Measurable g := by
        have hm : Measurable (fun p : ℝ × ℝ =>
            ({p : ℝ × ℝ | v * p.1 < p.2 ∧ p.2 < p.1}).indicator
              (fun p => i7KLower p.2) p) :=
          (measurable_i7KLower.comp measurable_snd).indicator
            ((measurableSet_lt (by fun_prop) measurable_snd).inter
              (measurableSet_lt measurable_snd measurable_fst))
        have hh := Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ)) hm
        convert hh using 1
        funext x
        unfold g
        rw [← lintegral_indicator measurableSet_Ioo]
        congr 1
      have hme : Measurable (fun t => ENNReal.ofReal (1 / t) * g (i7Ratio t v)) :=
        (by fun_prop : Measurable (fun t : ℝ => ENNReal.ofReal (1 / t))).mul
          (hg.comp (by unfold i7Ratio; fun_prop))
      unfold i7PlusLower
      change (∫⁻ t in Ioo 0 1, ENNReal.ofReal (1 / t) * ENNReal.ofReal (1 / (v * (1 - v))) *
        g (i7Ratio t v)) = ENNReal.ofReal (1 / (v * (1 - v))) *
          ∫⁻ x in Ioo 0 v, g x ∂i7OddsMeasure
      rw [← i7_lintegral_ratio hv hg, ← lintegral_const_mul _ hme]
      congr 1
      funext t
      ac_rfl
    _ = _ := by
      let g (v : ℝ) := ∫⁻ x in Ioo 0 v, (∫⁻ z in Ioo (v * x) x, i7KLower z) ∂i7OddsMeasure
      have hg : Measurable g := by
        let _ := sigmaFinite_i7OddsMeasure
        unfold g
        -- The moving endpoint may be expressed by a measurable indicator.
        let S : Set ((ℝ × ℝ) × ℝ) :=
          {p | 0 < p.1.2 ∧ p.1.2 < p.1.1 ∧ p.1.1 * p.1.2 < p.2 ∧ p.2 < p.1.2}
        have hs : MeasurableSet S :=
          (measurableSet_lt measurable_const (measurable_snd.comp measurable_fst)).inter
            ((measurableSet_lt (measurable_snd.comp measurable_fst)
              (measurable_fst.comp measurable_fst)).inter
              ((measurableSet_lt
                ((measurable_fst.comp measurable_fst).mul (measurable_snd.comp measurable_fst))
                measurable_snd).inter
                (measurableSet_lt measurable_snd (measurable_snd.comp measurable_fst))))
        have hm := (measurable_i7KLower.comp measurable_snd).indicator hs
        have h1 := Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ)) hm
        have h2 := Measurable.lintegral_prod_right' (ν := i7OddsMeasure) h1
        convert h2 using 1
        funext v
        rw [← lintegral_indicator measurableSet_Ioo]
        apply lintegral_congr
        intro x
        by_cases hx : x ∈ Ioo 0 v
        · rw [indicator_of_mem hx, ← lintegral_indicator measurableSet_Ioo]
          apply lintegral_congr
          intro z
          simp [S, Set.indicator, hx.1, hx.2, mem_Ioo]
        · rw [indicator_of_notMem hx]
          have he : ∀ z, S.indicator (i7KLower ∘ Prod.snd) ((v, x), z) = 0 := by
            intro z
            exact indicator_of_notMem (fun h => hx ⟨h.1, h.2.1⟩) _
          simp_rw [he, lintegral_zero]
      have hden : Measurable (fun x : ℝ => ENNReal.ofReal (1 / (x * (1 - x)))) := by fun_prop
      unfold i7OddsMeasure at ⊢
      exact (lintegral_withDensity_eq_lintegral_mul _ hden hg).symm

end QED.ThreeLoopE
