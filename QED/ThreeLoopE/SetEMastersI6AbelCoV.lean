/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6UnitAbel
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Tonelli and the Abel coordinates for the dotted set (e) master

The substitution \(p=xu\) is followed by the order swap on \(0<p<x<1\)
and the affine coordinate \(x=1-(1-p)k\).
-/

public section

open Set Real MeasureTheory
open scoped ENNReal

namespace QED.ThreeLoopE

/-- Swap the two Lebesgue integrals on the open unit triangle. -/
theorem i6_unit_triangle_swap (g : ℝ → ℝ → ℝ≥0∞)
    (hg : Measurable (fun p : ℝ × ℝ => g p.1 p.2)) :
    (∫⁻ y in Ioo (0 : ℝ) 1, ∫⁻ x in Ioo 0 y, g x y) =
      ∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ y in Ioo x 1, g x y := by
  let f (y x : ℝ) := if x < y then g x y else 0
  have hf : Measurable (Function.uncurry f) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      (hg.comp measurable_swap) measurable_const
  have he (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
      (∫⁻ x in Ioo 0 y, g x y) = ∫⁻ x in Ioo 0 1, f y x := by
    change _ = ∫⁻ x in Ioo 0 1, (Iio y).indicator (fun x => g x y) x
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    have hs : Iio y ∩ Ioo (0 : ℝ) 1 = Ioo 0 y := by
      ext x
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hy.2⟩⟩
    rw [hs]
  have hev (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      (∫⁻ y in Ioo 0 1, f y x) = ∫⁻ y in Ioo x 1, g x y := by
    change (∫⁻ y in Ioo 0 1, (Ioi x).indicator (fun y => g x y) y) = _
    rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
    have hs : Ioi x ∩ Ioo (0 : ℝ) 1 = Ioo x 1 := by
      ext y
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hx.1.trans h.1, h.2⟩⟩
    rw [hs]
  rw [setLIntegral_congr_fun measurableSet_Ioo he, lintegral_lintegral_swap hf.aemeasurable]
  exact setLIntegral_congr_fun measurableSet_Ioo hev

/-- The Abel coordinate change for a measurable nonnegative density. -/
theorem i6_unit_abel_cov (g : ℝ → ℝ → ℝ≥0∞)
    (hg : Measurable (fun q : ℝ × ℝ => g q.1 q.2)) :
    (∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ x in Ioo (0 : ℝ) 1, g x u) =
      ∫⁻ p in Ioo (0 : ℝ) 1, ∫⁻ k in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((1 - p) / i6UnitAbelX p k) *
          g (i6UnitAbelX p k) (p / i6UnitAbelX p k) := by
  let F (p x : ℝ) := ENNReal.ofReal (1 / x) * g x (p / x)
  have hF : Measurable (fun q : ℝ × ℝ => F q.1 q.2) := by
    unfold F
    exact (by fun_prop : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal (1 / q.2))).mul
      (hg.comp (show Measurable (fun q : ℝ × ℝ => (q.2, q.1 / q.2)) by fun_prop))
  rw [lintegral_lintegral_swap (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (ν := volume.restrict (Ioo (0 : ℝ) 1)) (f := fun u x => g x u)
    (hg.comp measurable_swap).aemeasurable]
  calc
    _ = ∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ p in Ioo 0 x, F p x := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      let T (p : ℝ) := p / x
      have hT : T '' Ioo 0 x = Ioo (0 : ℝ) 1 := by
        ext u
        constructor
        · rintro ⟨p, hp, rfl⟩
          exact ⟨div_pos hp.1 hx.1, (div_lt_one hx.1).2 hp.2⟩
        · intro hu
          exact ⟨u * x, ⟨mul_pos hu.1 hx.1,
            by simpa using mul_lt_mul_of_pos_right hu.2 hx.1⟩, mul_div_cancel_right₀ _ hx.1.ne'⟩
      have hd (p : ℝ) (_ : p ∈ Ioo 0 x) : HasDerivWithinAt T (1 / x) (Ioo 0 x) p :=
        ((hasDerivAt_id' p).div_const x).hasDerivWithinAt
      have hi : InjOn T (Ioo 0 x) := fun _ _ _ _ he => (div_left_inj' hx.1.ne').mp he
      rw [← hT, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd hi]
      simp only [abs_of_pos (one_div_pos.mpr hx.1), T, F]
    _ = ∫⁻ p in Ioo (0 : ℝ) 1, ∫⁻ x in Ioo p 1, F p x := i6_unit_triangle_swap F hF
    _ = _ := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
      have hP := sub_pos.mpr hp.2
      have hT : i6UnitAbelX p '' Ioo (0 : ℝ) 1 = Ioo p 1 := by
        ext x
        constructor
        · rintro ⟨k, hk, rfl⟩
          exact i6_unitAbelX_mem hp hk
        · intro hx
          refine ⟨(1 - x) / (1 - p), ⟨div_pos (sub_pos.mpr hx.2) hP, ?_⟩, ?_⟩
          · exact (div_lt_one hP).2 (by linarith [hx.1])
          · unfold i6UnitAbelX
            field_simp
            ring
      have hd (k : ℝ) (_ : k ∈ Ioo (0 : ℝ) 1) :
          HasDerivWithinAt (i6UnitAbelX p) (-(1 - p)) (Ioo 0 1) k := by
        unfold i6UnitAbelX
        simpa only [mul_one] using
          (((hasDerivAt_id' k).const_mul (1 - p)).const_sub 1).hasDerivWithinAt
      have hi : InjOn (i6UnitAbelX p) (Ioo (0 : ℝ) 1) := by
        intro a _ b _ he
        unfold i6UnitAbelX at he
        exact mul_left_cancel₀ hP.ne' (sub_right_injective he)
      rw [← hT, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd hi]
      refine setLIntegral_congr_fun measurableSet_Ioo fun k _ => ?_
      simp only [abs_neg, abs_of_pos hP, F, ← mul_assoc, ← ENNReal.ofReal_mul hP.le]
      rw [mul_one_div]

end QED.ThreeLoopE
