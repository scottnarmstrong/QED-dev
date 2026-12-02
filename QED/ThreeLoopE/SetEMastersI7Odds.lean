/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI7ScaleCoV
public import QED.ThreeLoopE.SetEMastersI7Scale
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Weighted unit-interval integration for the dotted I7

The last ratios carry the density 1/(v(1-v)). The measure of an interval
is a logarithmic odds ratio. In the region vX < z < min(v,X), this
reduces the product-measure slice to the same scale kernel.
-/

public section

open MeasureTheory Set Real
open scoped ENNReal Interval

namespace QED.ThreeLoopE

/-- The measure whose density is the derivative of the logarithmic odds. -/
@[expose] noncomputable def i7OddsMeasure : Measure ℝ :=
  (volume.restrict (Ioo 0 1)).withDensity (fun x => ENNReal.ofReal (1 / (x * (1 - x))))

/-- The lower integral form of the scale kernel. -/
@[expose] noncomputable def i7KLower (z : ℝ) : ℝ≥0∞ :=
  ∫⁻ p in Ioi 0, ENNReal.ofReal (log (1 + 1 / p) / (p + z))

theorem measurable_i7KLower : Measurable i7KLower := by
  unfold i7KLower
  have hm : Measurable (fun x : ℝ × ℝ => ENNReal.ofReal
      (log (1 + 1 / x.2) / (x.2 + x.1))) := by fun_prop
  exact hm.lintegral_prod_right'

theorem i7KLower_eq {z : ℝ} (hz : 0 < z) : i7KLower z = ENNReal.ofReal (i7ScaleK z) := by
  obtain ⟨hi, hv⟩ := integral_i7ScaleK hz
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun p => log (1 + 1 / p) / (p + z)) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun p hp => ?_
    have hp₀ : 0 < p := hp
    exact div_nonneg (log_nonneg (le_add_of_nonneg_right (by positivity))) (by positivity)
  rw [i7KLower, ← ofReal_integral_eq_lintegral_ofReal hi hnn, hv]

private theorem i7_log_odds_integral {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    (∫⁻ x in Ioo a b, ENNReal.ofReal (1 / (x * (1 - x)))) =
      ENNReal.ofReal (log (b / (1 - b)) - log (a / (1 - a))) := by
  let f (x : ℝ) := 1 / (x * (1 - x))
  have hpos (x : ℝ) (hx : x ∈ uIcc a b) : 0 < x ∧ 0 < 1 - x := by
    rw [uIcc_of_le hab.le] at hx
    exact ⟨ha.trans_le hx.1, sub_pos.mpr (hx.2.trans_lt hb)⟩
  have hc : ContinuousOn f (uIcc a b) := continuousOn_const.div (by fun_prop)
    (fun x hx => (mul_pos (hpos x hx).1 (hpos x hx).2).ne')
  have hi : IntegrableOn f (Ioo a b) := hc.intervalIntegrable.1.mono_set Ioo_subset_Ioc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo a b)] f := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => ?_
    have h := hpos x (uIcc_of_le hab.le ▸ Ioo_subset_Icc_self hx)
    exact div_nonneg zero_le_one (mul_pos h.1 h.2).le
  have hd (x : ℝ) (hx : x ∈ uIcc a b) :
      HasDerivAt (fun x => log (x / (1 - x))) (f x) x := by
    obtain ⟨hx0, hx1⟩ := hpos x hx
    have hs : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
      simpa using (hasDerivAt_id' x).const_sub 1
    have h := ((hasDerivAt_id' x).div hs hx1.ne').log (div_pos hx0 hx1).ne'
    refine h.congr_deriv ?_
    unfold f
    simp only [Pi.div_apply]
    field_simp [hx0.ne', hx1.ne']
    ring
  change (∫⁻ x in Ioo a b, ENNReal.ofReal (f x)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn,
    setIntegral_congr_set (Ioo_ae_eq_Ioc : Ioo a b =ᵐ[volume] Ioc a b),
    ← intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]

/-- The odds measure of an interval inside the unit interval. -/
theorem i7OddsMeasure_Ioo {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    i7OddsMeasure (Ioo a b) = ENNReal.ofReal (log (b / (1 - b)) - log (a / (1 - a))) := by
  unfold i7OddsMeasure
  rw [withDensity_apply _ measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (Ioo_subset_Ioo ha.le hb.le)]
  exact i7_log_odds_integral ha hab hb

/-- The scale kernel represented on the unit interval. -/
theorem i7KLower_eq_unit_integral {z : ℝ} (hz : 0 < z) :
    i7KLower z = ∫⁻ y in Ioo 0 1, ENNReal.ofReal (-log y / ((z + (1 - z) * y) * (1 - y))) := by
  rw [i7KLower, i7_lintegral_odds one_pos]
  refine setLIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
  have hy₀ := hy.1
  have hy₁ := sub_pos.mpr hy.2
  rw [← ENNReal.ofReal_mul (by positivity), one_mul,
    show 1 + 1 / (y / (1 - y)) = y⁻¹ by field_simp; ring, log_inv]
  congr 1
  have hd : 0 < z + (1 - z) * y := by nlinarith [mul_pos hz hy₁]
  have hdy : 0 < y / (1 - y) + z := by positivity
  apply (eq_div_iff (mul_pos hd hy₁).ne').2
  field_simp [hdy.ne', hy₁.ne']
  ring

private theorem i7_affine_interval_lintegral {z : ℝ} (hz : z < 1) (g : ℝ → ℝ≥0∞) :
    (∫⁻ x in Ioo z 1, g x) =
      ∫⁻ y in Ioo 0 1, ENNReal.ofReal (1 - z) * g (z + (1 - z) * y) := by
  have hz1 := sub_pos.mpr hz
  have hd (y : ℝ) (_hy : y ∈ Ioo (0 : ℝ) 1) :
      HasDerivWithinAt (fun y => z + (1 - z) * y) (1 - z) (Ioo 0 1) y :=
    ((((hasDerivAt_id' y).const_mul (1 - z)).const_add z).congr_deriv
      (mul_one (1 - z))).hasDerivWithinAt
  have hinj : InjOn (fun y => z + (1 - z) * y) (Ioo 0 1) := by
    intro x _ y _ h
    exact mul_left_cancel₀ hz1.ne' (add_left_cancel h)
  have he : (fun y => z + (1 - z) * y) '' Ioo 0 1 = Ioo z 1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨by linarith [mul_pos hz1 hy.1], by nlinarith [mul_pos hz1 (sub_pos.mpr hy.2)]⟩
    · rintro ⟨hx₀, hx₁⟩
      refine ⟨(x - z) / (1 - z), ⟨div_pos (sub_pos.mpr hx₀) hz1,
        (div_lt_one hz1).mpr (by linarith)⟩, ?_⟩
      field_simp
      ring
  rw [← he, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd hinj,
    abs_of_pos hz1]

/-- The product-measure slice in the final positive term. -/
theorem i7Odds_rectangle {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    (∫⁻ x in Ioo z 1, i7OddsMeasure (Ioo z (z / x)) ∂i7OddsMeasure) = i7KLower z := by
  have hz0 := hz.1
  have hz1 := sub_pos.mpr hz.2
  have he (x : ℝ) (hx : x ∈ Ioo z 1) :
      i7OddsMeasure (Ioo z (z / x)) = ENNReal.ofReal (log ((1 - z) / (x - z))) := by
    have hx0 : 0 < x := hz0.trans hx.1
    have hza : z < z / x := (lt_div_iff₀ hx0).2 (by nlinarith [mul_pos hz0 (sub_pos.mpr hx.2)])
    have hzb : z / x < 1 := (div_lt_one hx0).2 hx.1
    rw [i7OddsMeasure_Ioo hz0 hza hzb, ← log_div (by positivity) (by positivity)]
    congr 2
    field_simp
  rw [setLIntegral_congr_fun measurableSet_Ioo he, i7KLower_eq_unit_integral hz0]
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (log ((1 - z) / (x - z)))) := by fun_prop
  have hd : Measurable (fun x : ℝ => ENNReal.ofReal (1 / (x * (1 - x)))) := by fun_prop
  unfold i7OddsMeasure
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hd hm measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (Ioo_subset_Ioo hz0.le le_rfl),
    i7_affine_interval_lintegral hz.2]
  refine setLIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
  have hy0 := hy.1
  have hy1 := sub_pos.mpr hy.2
  have hxy : 0 < z + (1 - z) * y := by positivity
  have hx1 : 0 < 1 - (z + (1 - z) * y) := by nlinarith [mul_pos hz1 hy1]
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hz1.le,
    show (1 - z) / (z + (1 - z) * y - z) = y⁻¹ by field_simp; ring,
    log_inv]
  congr 1
  rw [show 1 - (z + (1 - z) * y) = (1 - z) * (1 - y) by ring]
  field_simp

theorem sigmaFinite_i7OddsMeasure : SigmaFinite i7OddsMeasure := by
  unfold i7OddsMeasure
  infer_instance

theorem ae_mem_i7OddsMeasure : ∀ᵐ x ∂i7OddsMeasure, x ∈ Ioo (0 : ℝ) 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)

theorem ae_ne_i7OddsMeasure (x : ℝ) : ∀ᵐ y ∂i7OddsMeasure, y ≠ x := by
  have he : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ x := by rw [ae_iff]; simp
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_of_ae he)

end QED.ThreeLoopE
