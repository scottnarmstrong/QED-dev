/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.Deriv
import QED.ThreeLoopD.SetDMastersI12RHighSBadUMixedDen
import QED.Polylog.ExtraIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Set (d), master I₁₂: evaluation of the mixed log moment

Integration by parts reduces the product of the two logarithms to the
dilogarithmic denominator integral.
-/

public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace QED.ThreeLoopD

open QED.Polylog

private noncomputable def i12HSBadUMixedPrim (s t : ℝ) : ℝ :=
  (t * log t - t) * log (1 - s + s * t) + 2 * t - t * log t -
    ((1 - s) / s) * log (1 - s + s * t)

private theorem hasDerivAt_i12HSBadUMixedPrim {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : 0 < t) :
    HasDerivAt (i12HSBadUMixedPrim s)
      (log t * log (1 - s + s * t) - (1 - s) * (log t / (1 - s + s * t))) t := by
  have ha : 0 < 1 - s + s * t := by linarith [hs.2, mul_pos hs.1 ht]
  have hL := (((hasDerivAt_id' t).const_mul s).const_add (1 - s)).log ha.ne'
  have hT := (hasDerivAt_id' t).mul (hasDerivAt_log ht.ne')
  have h := ((((hT.sub (hasDerivAt_id' t)).mul hL).add
    ((hasDerivAt_id' t).const_mul 2)).sub hT).sub (hL.const_mul ((1 - s) / s))
  apply h.congr_deriv
  simp only [mul_one, Pi.sub_apply, Pi.mul_apply]
  field_simp [ha.ne', hs.1.ne', ht.ne']
  ring_nf
  field_simp [ha.ne']
  ring

private theorem i12HSBadUMixedPrim_zero {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    Tendsto (i12HSBadUMixedPrim s) (𝓝[>] 0) (𝓝 (-((1 - s) / s) * log (1 - s))) := by
  have hL : ContinuousAt (fun t => log (1 - s + s * t)) 0 := by
    fun_prop (disch := simpa using sub_ne_zero.mpr hs.2.ne')
  have hl := hL.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simp only [mul_zero, add_zero] at hl
  have hI : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hT := tendsto_mul_log_zero
  unfold i12HSBadUMixedPrim
  simpa only [zero_sub, neg_zero, zero_mul, mul_zero, add_zero, sub_zero, neg_mul] using
    ((((hT.sub hI).mul hl).add (hI.const_mul 2)).sub hT).sub (hl.const_mul ((1 - s) / s))

/-- The two logarithms in the bulk coefficient have this closed mixed moment. -/
theorem i12HSBad_integral_log_affine_mul {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (∫ t in Ioo (0 : ℝ) 1, log t * log (1 - s + s * t)) =
      2 + ((1 - s) / s) * (log (1 - s) - Li₂ s - log (1 - s) ^ 2 / 2) := by
  let d : ℝ → ℝ := fun t => 1 - s + s * t
  have hD (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : 1 - s ≤ d t ∧ d t ≤ 1 := by
    dsimp [d]
    constructor
    · linarith [mul_nonneg hs.1.le ht.1.le]
    · nlinarith [mul_nonneg hs.1.le (sub_nonneg.mpr ht.2.le)]
  have ha := sub_pos.mpr hs.2
  have hlog : IntegrableOn log (Ioo (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      intervalIntegral.intervalIntegrable_log'
  have hm : Measurable (fun t => log (d t)) := by unfold d; fun_prop
  have hM : IntegrableOn (fun t => log t * log (d t)) (Ioo 0 1) := by
    refine hlog.mul_bdd (c := -log (1 - s)) hm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_)
    obtain ⟨hl, hh⟩ := hD t ht
    rw [Real.norm_eq_abs, abs_of_nonpos (log_nonpos (ha.le.trans hl) hh)]
    exact neg_le_neg (log_le_log ha hl)
  have hn : Measurable (fun t => (d t)⁻¹) := by unfold d; fun_prop
  have hN : IntegrableOn (fun t => log t / d t) (Ioo 0 1) := by
    simp only [div_eq_mul_inv]
    refine hlog.mul_bdd (c := (1 - s)⁻¹) hn.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_)
    have hl := (hD t ht).1
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (ha.le.trans hl))]
    exact inv_anti₀ ha hl
  have h1 := (hasDerivAt_i12HSBadUMixedPrim hs zero_lt_one).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun t ht => hasDerivAt_i12HSBadUMixedPrim hs ht.1)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 (hM.sub (hN.const_mul _)))
    (i12HSBadUMixedPrim_zero hs) h1
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_sub hM (hN.const_mul _), integral_const_mul, i12HSBad_integral_log_affine_div hs]
    at hFTC
  simp only [i12HSBadUMixedPrim, mul_one, sub_add_cancel, log_one, mul_zero, zero_add, sub_zero,
    neg_mul] at hFTC
  dsimp only [d] at hFTC
  linear_combination hFTC

end QED.ThreeLoopD
