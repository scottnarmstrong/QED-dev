/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI3EndpointNormalize

/-!
# Real trilogarithm primitives for the electron logarithms

The logarithm squared over one linear pole admits a real primitive
on either side of the pole. Inversion keeps the real trilogarithm
argument below one.
-/

public section

open Real Set Filter Topology MeasureTheory QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

/-- The continuous trilogarithm kernel on the real interval below one. -/
@[expose] noncomputable def i3eTrilogKernel (u : ℝ) : ℝ :=
  if u = 0 then 1 else dilogI u / u

/-- The real trilogarithm with origin zero and argument below one. -/
@[expose] noncomputable def i3eRealTrilog (u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..u, i3eTrilogKernel t

private theorem continuousOn_i3eTrilogKernel : ContinuousOn i3eTrilogKernel (Iio (1 : ℝ)) := by
  intro u hu
  rcases eq_or_ne u 0 with rfl | hu₀
  · have hh := (hasDerivAt_dilogI (x := 0) zero_lt_one).tendsto_slope_zero
    have hlim : Tendsto (fun u => dilogI u / u) (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
      simpa only [slope_def_field, zero_add, sub_zero, dilogI_zero, smul_eq_mul,
        inv_mul_eq_div, dilogKer,
        ite_true, neg_neg] using hh
    apply ContinuousAt.continuousWithinAt
    rw [ContinuousAt, ← nhdsNE_sup_pure (0 : ℝ), tendsto_sup]
    have h₀ : i3eTrilogKernel 0 = 1 := by simp only [i3eTrilogKernel, ite_true]
    refine ⟨?_, tendsto_pure_nhds _ _⟩
    rw [h₀]
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (ite_eq_right (show z ≠ 0 from hz)).symm
  · have hcont := (hasDerivAt_dilogI (mem_Iio.mp hu)).continuousAt.div continuousAt_id hu₀
    apply ContinuousAt.continuousWithinAt
    refine hcont.congr ?_
    filter_upwards [continuousAt_id.eventually_ne hu₀] with z hz
    exact (ite_eq_right (show z ≠ 0 from hz)).symm

/-- The derivative of the real trilogarithm away from zero. -/
theorem hasDerivAt_i3eRealTrilog {u : ℝ} (hu : u < 1) (hu₀ : u ≠ 0) :
    HasDerivAt i3eRealTrilog (dilogI u / u) u := by
  have hI : IntervalIntegrable i3eTrilogKernel volume 0 u := by
    refine (continuousOn_i3eTrilogKernel.mono fun t ht => ?_).intervalIntegrable
    rcases mem_uIcc.mp ht with h | h
    · exact lt_of_le_of_lt h.2 hu
    · exact lt_of_le_of_lt h.2 zero_lt_one
  have hcont := continuousOn_i3eTrilogKernel.continuousAt (Iio_mem_nhds hu)
  have h := intervalIntegral.integral_hasDerivAt_right hI
    (continuousOn_i3eTrilogKernel.stronglyMeasurableAtFilter isOpen_Iio u hu) hcont
  exact h.congr_deriv (by rw [i3eTrilogKernel, ite_eq_right hu₀])

private noncomputable def i3eLogSqDirect (k u : ℝ) : ℝ :=
  log u ^ 2 * log (1 - u / k) + 2 * log u * dilogI (u / k) - 2 * i3eRealTrilog (u / k)

private theorem hasDerivAt_i3eLogSqDirect {k u : ℝ} (hk : k ≠ 0) (hu : 0 < u)
    (hz : u / k < 1) :
    HasDerivAt (i3eLogSqDirect k) (log u ^ 2 / (u - k)) u := by
  have hZ := (hasDerivAt_id u).div_const k
  have hL := (hasDerivAt_id u).log hu.ne'
  have hS := (hZ.const_sub 1).log (sub_pos.mpr hz).ne'
  have hz₀ : u / k ≠ 0 := div_ne_zero hu.ne' hk
  have hD := (hasDerivAt_dilogI_of_ne hz hz₀).comp u hZ
  have hT := (hasDerivAt_i3eRealTrilog hz hz₀).comp u hZ
  have h := (((hL.pow 2).mul hS).add ((hL.const_mul 2).mul hD)).sub (hT.const_mul 2)
  refine h.congr_deriv ?_
  have hUK : u - k ≠ 0 := by
    intro he
    have huK := sub_eq_zero.mp he
    rw [huK, div_self hk] at hz
    exact (lt_irrefl _ hz)
  have hE : 1 - u / k = -(u - k) / k := by field_simp [hk]; ring
  simp only [id_eq, Nat.reduceSub, pow_one, Pi.pow_apply, Function.comp_apply]
  rw [hE]
  field_simp [hk, hu.ne', hUK]
  ring

/-- A real primitive of log²(u)/(u-k) for u positive and different from k. -/
@[expose] noncomputable def i3eLogSqPolePrim (k u : ℝ) : ℝ :=
  if k = 0 then log u ^ 3 / 3
  else if u / k < 1 then
    log u ^ 2 * log (1 - u / k) + 2 * log u * dilogI (u / k) - 2 * i3eRealTrilog (u / k)
  else
    log u ^ 3 / 3 +
      (log u⁻¹ ^ 2 * log (1 - u⁻¹ / k⁻¹) +
        2 * log u⁻¹ * dilogI (u⁻¹ / k⁻¹) - 2 * i3eRealTrilog (u⁻¹ / k⁻¹))

private theorem hasDerivAt_i3e_log_cube {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun y => log y ^ 3 / 3) (log u ^ 2 / u) u := by
  refine ((((hasDerivAt_id u).log hu.ne').pow 3).div_const 3).congr_deriv ?_
  simp only [id_eq, Nat.reduceSub]
  ring

/-- The primitive differentiates to the log square over the linear pole. -/
theorem hasDerivAt_i3eLogSqPolePrim {k u : ℝ} (hu : 0 < u) (hne : u ≠ k) :
    HasDerivAt (i3eLogSqPolePrim k) (log u ^ 2 / (u - k)) u := by
  by_cases hk : k = 0
  · subst k
    unfold i3eLogSqPolePrim
    simp only [ite_true, sub_zero]
    exact hasDerivAt_i3e_log_cube hu
  let z := fun y : ℝ => y / k
  have hZ : Continuous z := by unfold z; fun_prop
  by_cases hz : u / k < 1
  · refine (hasDerivAt_i3eLogSqDirect hk hu hz).congr_of_eventuallyEq ?_
    filter_upwards [hZ.continuousAt.eventually (gt_mem_nhds hz)] with y hy
    simp only [i3eLogSqPolePrim, ite_eq_right hk, ite_eq_left (show y / k < 1 from hy),
      i3eLogSqDirect]
  · have hz_ne : u / k ≠ 1 := fun h => hne (by simpa only [one_mul] using (div_eq_iff hk).mp h)
    have hz_gt : 1 < u / k := lt_of_le_of_ne (le_of_not_gt hz) hz_ne.symm
    have hk_pos : 0 < k := by
      rcases div_pos_iff.mp (zero_lt_one.trans hz_gt) with h | h
      · exact h.2
      · exact (lt_asymm hu h.1).elim
    have hu_gt : k < u := by simpa only [one_mul] using (lt_div_iff₀ hk_pos).mp hz_gt
    have hi : u⁻¹ / k⁻¹ < 1 := by
      rw [inv_div_inv]
      exact (div_lt_one hu).mpr hu_gt
    have hg := hasDerivAt_i3eLogSqDirect (inv_ne_zero hk) (inv_pos.mpr hu) hi
    have h := (hasDerivAt_i3e_log_cube hu).add (hg.comp u (hasDerivAt_inv hu.ne'))
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hZ.continuousAt.eventually (lt_mem_nhds hz_gt)] with y hy
      simp only [i3eLogSqPolePrim, ite_eq_right hk,
        ite_eq_right (not_lt_of_ge (show 1 < y / k from hy).le), i3eLogSqDirect,
        Function.comp_apply, Pi.add_apply]
    · simp only [log_inv, even_two.neg_pow]
      have hInvSub : u⁻¹ - k⁻¹ = -(u - k) / (u * k) := by
        field_simp [hu.ne', hk]
        ring
      rw [hInvSub]
      field_simp [hu.ne', hk, sub_ne_zero.mpr hne]
      ring

private theorem hasDerivAt_i3e_log_square {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun y => log y ^ 2 / 2) (log u / u) u := by
  refine ((((hasDerivAt_id u).log hu.ne').pow 2).div_const 2).congr_deriv ?_
  simp only [id_eq, Nat.reduceSub, pow_one]
  ring

private noncomputable def i3eLogDirect (k u : ℝ) : ℝ :=
  log u * log (1 - u / k) + dilogI (u / k)

private theorem hasDerivAt_i3eLogDirect {k u : ℝ} (hk : k ≠ 0) (hu : 0 < u)
    (hz : u / k < 1) :
    HasDerivAt (i3eLogDirect k) (log u / (u - k)) u := by
  have hZ := (hasDerivAt_id u).div_const k
  have hL := (hasDerivAt_id u).log hu.ne'
  have hS := (hZ.const_sub 1).log (sub_pos.mpr hz).ne'
  have hD := (hasDerivAt_dilogI_of_ne hz (div_ne_zero hu.ne' hk)).comp u hZ
  refine ((hL.mul hS).add hD).congr_deriv ?_
  have hUK : u - k ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he, div_self hk] at hz
    exact (lt_irrefl _ hz)
  have hE : 1 - u / k = -(u - k) / k := by field_simp [hk]; ring
  simp only [id_eq]
  rw [hE]
  field_simp [hk, hu.ne', hUK]
  ring

/-- Primitive of log(u)/(u-k) for u positive and different from k. -/
@[expose] noncomputable def i3eLogPolePrim (k u : ℝ) : ℝ :=
  if k = 0 then log u ^ 2 / 2
  else if u / k < 1 then log u * log (1 - u / k) + dilogI (u / k)
  else log u ^ 2 / 2 - (log u⁻¹ * log (1 - u⁻¹ / k⁻¹) + dilogI (u⁻¹ / k⁻¹))

/-- The derivative of the first-power logarithm primitive. -/
theorem hasDerivAt_i3eLogPolePrim {k u : ℝ} (hu : 0 < u) (hne : u ≠ k) :
    HasDerivAt (i3eLogPolePrim k) (log u / (u - k)) u := by
  by_cases hk : k = 0
  · subst k
    unfold i3eLogPolePrim
    simp only [ite_true, sub_zero]
    exact hasDerivAt_i3e_log_square hu
  let z := fun y : ℝ => y / k
  have hZ : Continuous z := by unfold z; fun_prop
  by_cases hz : u / k < 1
  · refine (hasDerivAt_i3eLogDirect hk hu hz).congr_of_eventuallyEq ?_
    filter_upwards [hZ.continuousAt.eventually (gt_mem_nhds hz)] with y hy
    simp only [i3eLogPolePrim, ite_eq_right hk, ite_eq_left (show y / k < 1 from hy),
      i3eLogDirect]
  · have hz_ne : u / k ≠ 1 := fun h => hne (by simpa only [one_mul] using (div_eq_iff hk).mp h)
    have hz_gt : 1 < u / k := lt_of_le_of_ne (le_of_not_gt hz) hz_ne.symm
    have hk_pos : 0 < k := by
      rcases div_pos_iff.mp (zero_lt_one.trans hz_gt) with h | h
      · exact h.2
      · exact (lt_asymm hu h.1).elim
    have hu_gt : k < u := by simpa only [one_mul] using (lt_div_iff₀ hk_pos).mp hz_gt
    have hi : u⁻¹ / k⁻¹ < 1 := by rw [inv_div_inv]; exact (div_lt_one hu).mpr hu_gt
    have hg := hasDerivAt_i3eLogDirect (inv_ne_zero hk) (inv_pos.mpr hu) hi
    have h := (hasDerivAt_i3e_log_square hu).sub (hg.comp u (hasDerivAt_inv hu.ne'))
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hZ.continuousAt.eventually (lt_mem_nhds hz_gt)] with y hy
      simp only [i3eLogPolePrim, ite_eq_right hk,
        ite_eq_right (not_lt_of_ge (show 1 < y / k from hy).le), i3eLogDirect,
        Function.comp_apply, Pi.sub_apply]
    · rw [log_inv, show u⁻¹ - k⁻¹ = -(u - k) / (u * k) by field_simp [hu.ne', hk]; ring]
      field_simp [hu.ne', hk, sub_ne_zero.mpr hne]
      ring

/-- The derivative of the real trilogarithm at the origin. -/
theorem hasDerivAt_i3eRealTrilog_zero : HasDerivAt i3eRealTrilog 1 0 := by
  have hI : IntervalIntegrable i3eTrilogKernel volume 0 0 := by simp
  have h₀ : (0 : ℝ) ∈ Iio 1 := zero_lt_one
  have hcont := continuousOn_i3eTrilogKernel.continuousAt (isOpen_Iio.mem_nhds h₀)
  exact (intervalIntegral.integral_hasDerivAt_right hI
    (continuousOn_i3eTrilogKernel.stronglyMeasurableAtFilter isOpen_Iio 0 h₀)
    hcont).congr_deriv (by simp only [i3eTrilogKernel, ite_true])

end QED.ThreeLoopE
