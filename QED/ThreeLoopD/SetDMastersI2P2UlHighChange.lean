/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import QED.ThreeLoopD.SetDMastersI2P1FSub
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Algebra.Order.Group.Pointwise.Interval

/-!
# Rationalization of the high branch

First scale the shifted photon variable by the electron factor.
Rationalizing the scaled parameter changes the high branch condition
into a variable lower limit in the electron coordinate.
-/

public section

open Set Real MeasureTheory Function
open scoped ENNReal Pointwise

namespace QED.ThreeLoopD

/-- Rationalized parameter in the high branch. -/
@[expose] noncomputable def i2P2Ul_lambda (t : ℝ) : ℝ := (1-t)^2/t

theorem i2P2Ul_lambda_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < i2P2Ul_lambda t := by
  unfold i2P2Ul_lambda
  have ht0 := ht.1
  have ht1 := sub_pos.mpr ht.2
  positivity

theorem i2P2Ul_lambda_lt {t z : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hz : z ∈ Ioo (0 : ℝ) 1) :
    i2P2Ul_lambda z < i2P2Ul_lambda t ↔ t < z := by
  unfold i2P2Ul_lambda
  have ht0 := ht.1
  have hz0 := hz.1
  have h : (0 : ℝ) < 1-t*z := by nlinarith [mul_pos ht0 (sub_pos.mpr hz.2), ht.2]
  change (1-z)^2/z < (1-t)^2/t ↔ t < z
  rw [← sub_pos (a := (1-t)^2/t), show (1-t)^2/t-(1-z)^2/z = (z-t)*(1-t*z)/(t*z) by
    field_simp [ht0.ne', hz0.ne']
    ring, div_pos_iff_of_pos_right (mul_pos ht0 hz0), mul_pos_iff_of_pos_right h, sub_pos]

private theorem i2P2Ul_lint_square (F : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioo (0 : ℝ) 1, F t =
      ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (2*s) * F (s^2) := by
  have himg : (fun s : ℝ => s^2) '' Ioo 0 1 = Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨s, ⟨h0,h1⟩, rfl⟩
      exact ⟨sq_pos_of_pos h0, by nlinarith [mul_pos h0 (sub_pos.mpr h1)]⟩
    · intro hx
      exact ⟨sqrt x, ⟨sqrt_pos.mpr hx.1, (sqrt_lt' zero_lt_one).2 (by simpa using hx.2)⟩,
        sq_sqrt hx.1.le⟩
  have hd (s : ℝ) :
      HasDerivWithinAt (fun s : ℝ => s^2) (2*s) (Ioo 0 1) s := by
    simpa only [Pi.pow_def, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
      ((hasDerivAt_id' s).pow 2).hasDerivWithinAt (s := Ioo 0 1)
  have hinj : InjOn (fun s : ℝ => s^2) (Ioo 0 1) :=
    fun a ha b hb h => (sq_eq_sq₀ ha.1.le hb.1.le).1 h
  conv_lhs => rw [← himg]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo (fun s _ => hd s) hinj]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  rw [abs_of_pos (mul_pos two_pos hs.1)]

/-- Direct rationalizing substitution for the measure `dμ/μ`. -/
theorem i2P2Ul_lint_lambda (G : ℝ → ℝ≥0∞) :
    ∫⁻ μ in Ioi (0 : ℝ), ENNReal.ofReal (1/μ) * G μ =
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1+t)/(t*(1-t))) * G (i2P2Ul_lambda t) := by
  rw [i2P1FSub_s, i2P2Ul_lint_square (fun t =>
    ENNReal.ofReal ((1+t)/(t*(1-t))) * G (i2P2Ul_lambda t))]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have h0 := hs.1
  have h1 : 0 < 1-s^2 := by nlinarith [hs.2, mul_pos hs.1 (sub_pos.mpr hs.2)]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  unfold i2P2Ul_lambda
  congr 2
  field_simp

private theorem i2P2Ul_high_scale {c : ℝ} (hc : 0 < c) (F : ℝ → ℝ≥0∞) :
    ∫⁻ ρ in Ioi (1 : ℝ), ENNReal.ofReal (1/ρ) * F ρ =
      ∫⁻ μ in Ioi c, ENNReal.ofReal (1/μ) * F (μ/c) := by
  have himg : (fun μ : ℝ => μ/c) '' Ioi c = Ioi 1 := by
    ext x
    constructor
    · rintro ⟨μ, hμ, rfl⟩
      exact (one_lt_div hc).2 hμ
    · intro (hx : 1 < x)
      exact ⟨x*c, show c < x*c by simpa only [one_mul] using mul_lt_mul_of_pos_right hx hc,
        mul_div_cancel_right₀ _ hc.ne'⟩
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun μ _ => ((hasDerivAt_id' μ).div_const c).hasDerivWithinAt)
    (fun a _ b _ h => by simpa [hc.ne'] using h)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun μ (hμ : c < μ) => ?_
  rw [abs_of_pos (one_div_pos.mpr hc), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

/-- Change from the high branch in `ρ` to the rationalized angular slice `t<z<1`. -/
theorem i2P2Ul_high_change {G : ℝ → ℝ → ℝ≥0∞}
    (hG : Measurable (uncurry G)) :
    ∫⁻ ρ in Ioi (1 : ℝ), ENNReal.ofReal (1/ρ) * ∫⁻ z in Ioo (0 : ℝ) 1, G ρ z =
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1+t)/(t*(1-t))) *
        ∫⁻ z in Ioo t 1, G (i2P2Ul_lambda t / i2P2Ul_lambda z) z := by
  let lam := i2P2Ul_lambda
  let H (μ z : ℝ) := if lam z < μ then G (μ/lam z) z else 0
  have hlam : Measurable lam := by unfold lam i2P2Ul_lambda; fun_prop
  have hi : Measurable (uncurry H) :=
    Measurable.ite (measurableSet_lt (hlam.comp measurable_snd) measurable_fst)
      (hG.comp ((measurable_fst.div (hlam.comp measurable_snd)).prodMk measurable_snd))
      measurable_const
  have h₁ : Measurable (uncurry fun ρ z : ℝ => ENNReal.ofReal (1/ρ) * G ρ z) :=
    (ENNReal.measurable_ofReal.comp (measurable_const.div measurable_fst)).mul hG
  have h₂ : Measurable (uncurry fun z μ : ℝ => ENNReal.ofReal (1/μ) * H μ z) :=
    (ENNReal.measurable_ofReal.comp (measurable_const.div measurable_snd)).mul
      (hi.comp measurable_swap)
  calc
    _ = ∫⁻ ρ in Ioi (1 : ℝ), ∫⁻ z in Ioo (0 : ℝ) 1, ENNReal.ofReal (1/ρ) * G ρ z :=
      setLIntegral_congr_fun measurableSet_Ioi fun _ _ =>
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ z in Ioo (0 : ℝ) 1, ∫⁻ ρ in Ioi (1 : ℝ), ENNReal.ofReal (1/ρ) * G ρ z :=
      lintegral_lintegral_swap h₁.aemeasurable
    _ = ∫⁻ z in Ioo (0 : ℝ) 1, ∫⁻ μ in Ioi (0 : ℝ), ENNReal.ofReal (1/μ) * H μ z := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
      have hp : 0 < lam z := i2P2Ul_lambda_pos hz
      rw [i2P2Ul_high_scale hp]
      have he (μ : ℝ) : ENNReal.ofReal (1/μ) * H μ z =
          (Ioi (lam z)).indicator (fun μ => ENNReal.ofReal (1/μ) * G (μ/lam z) z) μ := by
        unfold H
        by_cases h : lam z < μ
        · rw [ite_eq_left h, indicator_of_mem (show μ ∈ Ioi (lam z) from h)]
        · rw [ite_eq_right h, indicator_of_notMem (show μ ∉ Ioi (lam z) from h), mul_zero]
      simp_rw [he]
      rw [setLIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_left hp.le]
    _ = ∫⁻ μ in Ioi (0 : ℝ), ∫⁻ z in Ioo (0 : ℝ) 1, ENNReal.ofReal (1/μ) * H μ z :=
      lintegral_lintegral_swap h₂.aemeasurable
    _ = ∫⁻ μ in Ioi (0 : ℝ), ENNReal.ofReal (1/μ) * ∫⁻ z in Ioo (0 : ℝ) 1, H μ z :=
      setLIntegral_congr_fun measurableSet_Ioi fun _ _ =>
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1+t)/(t*(1-t))) *
          ∫⁻ z in Ioo (0 : ℝ) 1, H (lam t) z := i2P2Ul_lint_lambda _
    _ = _ := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      congr 1
      have he (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) :
          H (lam t) z = (Ioi t).indicator (fun z => G (lam t/lam z) z) z := by
        unfold H
        by_cases h : t < z
        · rw [ite_eq_left ((i2P2Ul_lambda_lt ht hz).2 h),
            indicator_of_mem (show z ∈ Ioi t from h)]
        · rw [ite_eq_right (fun hh => h ((i2P2Ul_lambda_lt ht hz).1 hh)),
            indicator_of_notMem (show z ∉ Ioi t from h)]
      rw [setLIntegral_congr_fun measurableSet_Ioo he, setLIntegral_indicator measurableSet_Ioi]
      rw [show Ioi t ∩ Ioo (0 : ℝ) 1 = Ioo t 1 by
        ext z : 1
        simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
        exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,ht.1.trans h.1,h.2⟩⟩]

end QED.ThreeLoopD
