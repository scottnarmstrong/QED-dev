/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.Deriv
import QED.Polylog.ExtraIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Set (d), master I₁₂: dilogarithmic primitive of the mixed moment

The substitution `u = s t / (1 - s + s t)` gives a dilogarithm at an
argument in the unit interval. The mixed log moment uses the resulting
integral of a log divided by an affine function.
-/

public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace QED.ThreeLoopD

open QED.Polylog

private noncomputable def i12HSBadUDen (s t : ℝ) : ℝ := 1 - s + s * t

private noncomputable def i12HSBadUDenArg (s t : ℝ) : ℝ := s * t / i12HSBadUDen s t

private noncomputable def i12HSBadUDenPrim (s t : ℝ) : ℝ :=
  let u := i12HSBadUDenArg s t
  (-log t * log (1 - u) - Li₂ u - log (1 - u) ^ 2 / 2) / s

private theorem i12HSBadUDen_pos {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : 0 ≤ t) :
    0 < i12HSBadUDen s t := by
  unfold i12HSBadUDen
  linarith [hs.2, mul_nonneg hs.1.le ht]

private theorem i12HSBadUDenArg_mem {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : 0 < t) :
    i12HSBadUDenArg s t ∈ Ioo (0 : ℝ) 1 := by
  have hd := i12HSBadUDen_pos hs ht.le
  exact ⟨div_pos (mul_pos hs.1 ht) hd, (div_lt_one hd).2 (by unfold i12HSBadUDen; linarith [hs.2])⟩

private theorem i12HSBadUDenArg_deriv {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : 0 < t) :
    HasDerivAt (i12HSBadUDenArg s) (s * (1 - s) / i12HSBadUDen s t ^ 2) t := by
  have hd := ((hasDerivAt_id t).const_mul s).const_add (1 - s)
  apply (((hasDerivAt_id t).const_mul s).div hd (i12HSBadUDen_pos hs ht.le).ne').congr_deriv
  simp only [id_eq, mul_one, i12HSBadUDen]
  congr 1
  ring

private theorem i12HSBadUDenPrim_deriv {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : 0 < t) :
    HasDerivAt (i12HSBadUDenPrim s) (log t / i12HSBadUDen s t) t := by
  let u := i12HSBadUDenArg s t
  have hu : u ∈ Ioo 0 1 := i12HSBadUDenArg_mem hs ht
  have hU : |u| < 1 := by rw [abs_of_pos hu.1]; exact hu.2
  have hd := i12HSBadUDenArg_deriv hs ht
  have h1 := (hd.const_sub 1).log (sub_ne_zero.mpr hu.2.ne')
  have h2 := (hasDerivAt_Li₂ hU hu.1.ne').comp t hd
  have h3 := (hasDerivAt_log ht.ne').neg
  apply ((((h3.mul h1).sub h2).sub ((h1.pow 2).div_const 2)).div_const s).congr_deriv
  dsimp only [u, Pi.neg_apply]
  have hDen := (i12HSBadUDen_pos hs ht.le).ne'
  have hu₁ : i12HSBadUDenArg s t ≠ 0 := hu.1.ne'
  have hu₂ : 1 - i12HSBadUDenArg s t ≠ 0 := sub_ne_zero.mpr hu.2.ne'
  field_simp [hu₁, hu₂, hDen, ht.ne', hs.1.ne']
  generalize log t = T
  generalize log (1 - i12HSBadUDenArg s t) = U
  unfold i12HSBadUDenArg i12HSBadUDen at *
  field_simp [hDen, hs.1.ne', ht.ne', sub_ne_zero.mpr hs.2.ne']
  ring

private theorem i12HSBadUDenPrim_zero {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    Tendsto (i12HSBadUDenPrim s) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (i12HSBadUDenArg s) 0 := by
    unfold i12HSBadUDenArg i12HSBadUDen
    fun_prop (disch := simpa using sub_ne_zero.mpr hs.2.ne')
  have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have ht₀ : Tendsto (i12HSBadUDenArg s) (𝓝[>] 0) (𝓝 0) := by
    simpa [i12HSBadUDenArg] using ht
  have hLi : Tendsto (Li₂ ∘ i12HSBadUDenArg s) (𝓝[>] 0) (𝓝 0) := by
    conv_rhs => rw [← Li₂_zero]
    apply tendsto_Li₂_comp (by norm_num) ht₀
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hu := i12HSBadUDenArg_mem hs ht.1
    exact ⟨by linarith [hu.1], hu.2.le⟩
  have hL : Tendsto (fun t => log (1 - i12HSBadUDenArg s t)) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub ht₀
    simpa only [sub_zero, log_one] using h.log (by norm_num)
  have hTL : Tendsto (fun t => log t * log (1 - i12HSBadUDenArg s t)) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_mul_log_zero.abs).const_mul (s / (1 - s))
    rw [abs_zero, mul_zero] at h
    refine squeeze_zero_norm' ?_ h
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hD := i12HSBadUDen_pos hs ht.1.le
    have ha := sub_pos.mpr hs.2
    have hu := i12HSBadUDenArg_mem hs ht.1
    have he : 1 - i12HSBadUDenArg s t = (i12HSBadUDen s t / (1 - s))⁻¹ := by
      unfold i12HSBadUDenArg i12HSBadUDen at *
      field_simp [hD.ne', ha.ne']
      ring
    have hq : 1 ≤ i12HSBadUDen s t / (1 - s) := by
      apply (one_le_div ha).2
      unfold i12HSBadUDen
      linarith [mul_nonneg hs.1.le ht.1.le]
    have hlog := log_le_sub_one_of_pos (div_pos hD ha)
    have hle : i12HSBadUDen s t / (1 - s) - 1 = (s / (1 - s)) * t := by
      unfold i12HSBadUDen
      field_simp
      ring
    rw [hle] at hlog
    rw [Real.norm_eq_abs, abs_mul, he, log_inv, abs_neg, abs_of_nonneg (log_nonneg hq),
      abs_mul, abs_of_pos ht.1]
    calc
      _ ≤ |log t| * ((s / (1 - s)) * t) := mul_le_mul_of_nonneg_left hlog (abs_nonneg _)
      _ = _ := by ring
  unfold i12HSBadUDenPrim
  simpa only [zero_sub, neg_zero, neg_mul, Function.comp_apply,
    zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div] using
    ((hTL.neg.sub hLi).sub ((hL.pow 2).div_const 2)).div_const s

/-- The denominator integral in the second bulk log moment. -/
theorem i12HSBad_integral_log_affine_div {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (∫ t in Ioo (0 : ℝ) 1, log t / (1 - s + s * t)) =
      -(Li₂ s + log (1 - s) ^ 2 / 2) / s := by
  have ha := sub_pos.mpr hs.2
  have hm : Measurable (fun t => log t / i12HSBadUDen s t) := by
    unfold i12HSBadUDen
    fun_prop
  have hlog : IntegrableOn log (Ioo (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      intervalIntegral.intervalIntegrable_log'
  have hInt : IntegrableOn (fun t => log t / i12HSBadUDen s t) (Ioo 0 1) := by
    refine (hlog.norm.const_mul (1 - s)⁻¹).mono' hm.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_
    have hD := i12HSBadUDen_pos hs ht.1.le
    rw [norm_div, Real.norm_of_nonneg hD.le, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_left (norm_nonneg _) ha (by
      unfold i12HSBadUDen
      linarith [mul_nonneg hs.1.le ht.1.le])
  have h1 := (i12HSBadUDenPrim_deriv hs zero_lt_one).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun t (ht : t ∈ Ioo (0 : ℝ) 1) => i12HSBadUDenPrim_deriv hs ht.1)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hInt)
    (i12HSBadUDenPrim_zero hs) h1
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, sub_zero] at hFTC
  change (∫ t in Ioo (0 : ℝ) 1, log t / i12HSBadUDen s t) = _
  rw [hFTC]
  have harg : i12HSBadUDenArg s 1 = s := by unfold i12HSBadUDenArg i12HSBadUDen; simp
  simp only [i12HSBadUDenPrim, harg, log_one, neg_zero, zero_mul, zero_sub]
  ring

end QED.ThreeLoopD
