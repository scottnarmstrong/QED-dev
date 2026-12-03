/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6ValuePair
import QED.DimReg.BetaPrime
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Compact coordinates for the constant period of the dotted set (e) master

The total massive scale is \(t=c+n\), the photon share is \(x=n/t\),
and the compact scale is \(u=t/(1+t)\). Tonelli and one-variable
changes of variables give the joint Jacobian \(u/(1-u)^3\).
-/

public section

open MeasureTheory Set Real QED.DimReg QED.TwoLoop.UnitXClose
open scoped ENNReal

namespace QED.ThreeLoopE

private theorem i6_triangle_swap (g : ℝ → ℝ → ℝ≥0∞)
    (hg : Measurable (fun p : ℝ × ℝ => g p.1 p.2)) :
    (∫⁻ n in Ioi (0 : ℝ), ∫⁻ t in Ioi n, g (t - n) n) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ n in Ioo 0 t, g (t - n) n := by
  let f (n t : ℝ) := if n < t then g (t - n) n else 0
  have hf : Measurable (Function.uncurry f) := by
    change Measurable (fun p : ℝ × ℝ => if p.1 < p.2 then g (p.2 - p.1) p.1 else 0)
    refine Measurable.ite (measurableSet_lt measurable_fst measurable_snd) ?_ measurable_const
    exact hg.comp (Measurable.prodMk (measurable_snd.sub measurable_fst) measurable_fst)
  have he (n : ℝ) (hn : n ∈ Ioi (0 : ℝ)) :
      (∫⁻ t in Ioi n, g (t - n) n) = ∫⁻ t in Ioi 0, f n t := by
    have hh : Ioi n ∩ Ioi (0 : ℝ) = Ioi n := inter_eq_left.mpr
      (fun t ht => lt_trans hn ht)
    change _ = ∫⁻ t in Ioi 0, (Ioi n).indicator (fun t => g (t - n) n) t
    rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, hh]
  have hev (t : ℝ) :
      (∫⁻ n in Ioi (0 : ℝ), f n t) = ∫⁻ n in Ioo 0 t, g (t - n) n := by
    change (∫⁻ n in Ioi 0, (Iio t).indicator (fun n => g (t - n) n) n) = _
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      inter_comm]
    rfl
  rw [setLIntegral_congr_fun measurableSet_Ioi he, lintegral_lintegral_swap hf.aemeasurable]
  exact setLIntegral_congr_fun measurableSet_Ioi fun t _ => hev t

private theorem i6_add_scale_chart (g : ℝ → ℝ → ℝ≥0∞)
    (hg : Measurable (fun p : ℝ × ℝ => g p.1 p.2)) :
    (∫⁻ n in Ioi (0 : ℝ), ∫⁻ c in Ioi (0 : ℝ), g c n) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x in Ioo (0 : ℝ) 1,
        ENNReal.ofReal t * g (t * (1 - x)) (t * x) := by
  calc
    _ = ∫⁻ n in Ioi (0 : ℝ), ∫⁻ t in Ioi n, g (t - n) n := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun n _ => ?_
      have he : (fun t => t - n) '' Ioi n = Ioi (0 : ℝ) := by
        ext c
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact sub_pos.mpr ht
        · intro hc
          have hc0 : 0 < c := hc
          exact ⟨c + n, show n < c + n by linarith, add_sub_cancel_right c n⟩
      have hd (t : ℝ) (_ : t ∈ Ioi n) :
          HasDerivWithinAt (fun t => t - n) 1 (Ioi n) t :=
        ((hasDerivAt_id' t).sub_const n).hasDerivWithinAt
      have hi : InjOn (fun t => t - n) (Ioi n) :=
        fun _ _ _ _ eq => sub_left_injective eq
      rw [← he, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hi]
      simp
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ n in Ioo 0 t, g (t - n) n :=
      i6_triangle_swap g hg
    _ = _ := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := ht
      have he : (fun x => t * x) '' Ioo (0 : ℝ) 1 = Ioo 0 t := by
        ext n
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨mul_pos ht0 hx.1, by simpa using mul_lt_mul_of_pos_left hx.2 ht0⟩
        · intro hn
          refine ⟨n / t, ⟨div_pos hn.1 ht0, (div_lt_one ht0).2 hn.2⟩, ?_⟩
          field_simp
      have hd (x : ℝ) (_ : x ∈ Ioo (0 : ℝ) 1) :
          HasDerivWithinAt (fun x => t * x) t (Ioo 0 1) x := by
        simpa only [mul_one] using ((hasDerivAt_id' x).const_mul t).hasDerivWithinAt
      have hi : InjOn (fun x => t * x) (Ioo (0 : ℝ) 1) :=
        fun _ _ _ _ eq => mul_left_cancel₀ ht0.ne' eq
      rw [← he, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd hi]
      simp only [abs_of_pos ht0, mul_sub, mul_one]

/-- Joint change to the compact scale and photon share. -/
theorem i6_pair_orthant_to_square (g : ℝ → ℝ → ℝ≥0∞)
    (hg : Measurable (fun p : ℝ × ℝ => g p.1 p.2)) :
    (∫⁻ n in Ioi (0 : ℝ), ∫⁻ c in Ioi (0 : ℝ), g c n) =
      ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (u / (1 - u) ^ 3) *
        g ((u / (1 - u)) * (1 - x)) ((u / (1 - u)) * x) := by
  rw [i6_add_scale_chart g hg, ← image_betaPrimeSubst one_pos,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun _ hu => hasDerivWithinAt_betaPrimeSubst one_pos hu) (injOn_betaPrimeSubst one_pos)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  have hpos := hu.1
  have hU := sub_pos.mpr hu.2
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (betaPrimeSubst 1 u) *
      g (betaPrimeSubst 1 u * (1 - x)) (betaPrimeSubst 1 u * x)) :=
    measurable_const.mul (hg.comp (show Measurable (fun x : ℝ =>
      (betaPrimeSubst 1 u * (1 - x), betaPrimeSubst 1 u * x)) by fun_prop))
  rw [← lintegral_const_mul _ hm]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _)]
  have hp : 0 < betaPrimeSubstDeriv 1 u := by unfold betaPrimeSubstDeriv; positivity
  rw [abs_of_pos hp]
  simp only [betaPrimeSubst, betaPrimeSubstDeriv, one_mul]
  congr 2
  field_simp

end QED.ThreeLoopE
