/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2ScaleCorrection
import QED.ThreeLoopE.SetEMastersI4P1ScaleBasic
import QED.ThreeLoopE.SetEMastersI4P2ScaleTrilog
import QED.Polylog.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Set (e), master I₄: definite integration by parts of the photon dilogarithm

The logarithm used to integrate the simple pole is normalized at zero when
the pole is separated from the interval. At the scale pole, the dilogarithm
vanishes to first order, so its product with the scale logarithm also vanishes.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology QED.Polylog
open QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

/-- A logarithmic primitive of the scale pole. -/
noncomputable def i4ScaleTestLog (e s : ℝ) : ℝ :=
  if e = 0 then log s else log (1 - (1 / e) * s)

private theorem i4_scale_pole_parameter {e : ℝ} (he : e < 0 ∨ 1 < e) : 1 / e < 1 := by
  rcases he with h | h
  · exact (div_neg_of_pos_of_neg zero_lt_one h).trans zero_lt_one
  · exact (div_lt_one (zero_lt_one.trans h)).2 h

private theorem i4_scale_ratio_deriv {z p s : ℝ}
    (hz : z ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) (hs : s ∈ Ioo 0 1) :
    let d := 1 - z * (1 - z) / p
    HasDerivAt (fun t => Li₂ (i4P2ScaleRatio z p t))
      (-i4P2ScaleL z p s * (1 / s - p / (1 - p * s) + d / (1 - d * s))) s := by
  dsimp only
  let H := z * (1 - z) / p
  let d := 1 - H
  let X (t : ℝ) := 1 - p * t
  let Y (t : ℝ) := 1 - d * t
  have hH : 0 < H := div_pos (mul_pos hz.1 (sub_pos.mpr hz.2)) hp.1
  have hX : 0 < X s := i4_scale_affine_pos hp.2 (Ioo_subset_Icc_self hs)
  have hY : 0 < Y s := i4_scale_affine_pos (sub_lt_self 1 hH) (Ioo_subset_Icc_self hs)
  have hX' : HasDerivAt X (-p) s := by
    simpa only [mul_one] using ((hasDerivAt_id' s).const_mul p).const_sub 1
  have hY' : HasDerivAt Y (-d) s := by
    simpa only [mul_one] using ((hasDerivAt_id' s).const_mul d).const_sub 1
  have h := (((hasDerivAt_id' s).mul_const H).mul hX').div hY' hY.ne'
  have hr := i4P2_scale_ratio_mem hz hp hs
  have hq := (hasDerivAt_Li₂ (by rw [abs_of_pos hr.1]; exact hr.2) hr.1.ne').comp s h
  refine hq.congr_deriv ?_
  let L := i4P2ScaleL z p s
  change (-log (1 - i4P2ScaleRatio z p s) / i4P2ScaleRatio z p s) *
    (((1 * H * X s + s * H * -p) * Y s - s * H * X s * -d) / Y s ^ 2) =
      -L * (1 / s - p / X s + d / Y s)
  rw [i4P2_scale_log_complement hz hp hs]
  change (-L / (s * H * X s / Y s)) *
    (((1 * H * X s + s * H * -p) * Y s - s * H * X s * -d) / Y s ^ 2) = _
  field_simp [hH.ne', hs.1.ne', hX.ne', hY.ne']
  ring

private theorem i4_scale_test_log_deriv {e s : ℝ} (he : e = 0 ∨ e < 0 ∨ 1 < e)
    (hs : s ∈ Ioo 0 1) : HasDerivAt (i4ScaleTestLog e) (1 / (s - e)) s := by
  rcases he with rfl | he
  · have ee : i4ScaleTestLog 0 = log := by funext t; simp [i4ScaleTestLog]
    simpa only [ee, sub_zero, one_div] using hasDerivAt_log hs.1.ne'
  have he0 : e ≠ 0 := by rcases he with he | he <;> linarith
  have h := i4_hasDerivAt_scale_log (i4_scale_affine_pos (i4_scale_pole_parameter he)
    (Ioo_subset_Icc_self hs))
  have ee : 1 - (1 / e) * s = -(1 / e) * (s - e) := by
    field_simp
    ring
  have h' := h.congr_deriv (show -(1 / e) / (1 - (1 / e) * s) = 1 / (s - e) from by
    rw [ee]
    simpa only [mul_one] using
      mul_div_mul_left 1 (s - e) (neg_ne_zero.mpr (div_ne_zero one_ne_zero he0)))
  exact h'.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [i4ScaleTestLog, he0])

private theorem i4_scale_ratio_closed {z p : ℝ} (hz : z ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) :
    ContinuousOn (i4P2ScaleRatio z p) (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, i4P2ScaleRatio z p s ∈ Icc 0 1 ∧ i4P2ScaleRatio z p s < 1 := by
  let H := z * (1 - z) / p
  let d := 1 - H
  have hH : 0 < H := div_pos (mul_pos hz.1 (sub_pos.mpr hz.2)) hp.1
  have hd : d < 1 := sub_lt_self 1 hH
  constructor
  · unfold i4P2ScaleRatio
    exact ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun s hs => (i4_scale_affine_pos hd hs).ne')
  · intro s hs
    have hX := i4_scale_affine_pos hp.2 hs
    have hY := i4_scale_affine_pos hd hs
    have hZ1 := i4_scale_affine_pos hz.2 hs
    have hZ2 := i4_scale_affine_pos (sub_lt_self 1 hz.1) hs
    have h0 : 0 ≤ i4P2ScaleRatio z p s :=
      div_nonneg (mul_nonneg (mul_nonneg hs.1 hH.le) hX.le) hY.le
    have e : (1 - d * s) - s * H * (1 - p * s) =
        (1 - z * s) * (1 - (1 - z) * s) := by
      unfold d H
      field_simp [hp.1.ne']
      ring
    have h1 : i4P2ScaleRatio z p s < 1 := by
      change s * H * (1 - p * s) / (1 - d * s) < 1
      rw [div_lt_one hY, ← sub_pos, e]
      exact mul_pos hZ1 hZ2
    exact ⟨⟨h0, h1.le⟩, h1⟩

private theorem i4_scale_dilog_zero_factors {z p : ℝ} (hz : z ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) :
    ∃ G : ℝ → ℝ, ContinuousOn G (Icc 0 1) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, Li₂ (i4P2ScaleRatio z p s) = s * G s := by
  let H := z * (1 - z) / p
  let d := 1 - H
  let X (t : ℝ) := 1 - p * t
  let Y (t : ℝ) := 1 - d * t
  let R := i4P2ScaleRatio z p
  let G (t : ℝ) := (H * X t / Y t) * i4TrilogKernel (R t)
  have hd : d < 1 := sub_lt_self 1 (div_pos (mul_pos hz.1 (sub_pos.mpr hz.2)) hp.1)
  obtain ⟨hR, hmem⟩ := i4_scale_ratio_closed hz hp
  have hC : ContinuousOn (fun s => H * X s / Y s) (Icc 0 1) :=
    ContinuousOn.div (by unfold X; fun_prop) (by unfold Y; fun_prop)
      (fun s hs => (i4_scale_affine_pos hd hs).ne')
  refine ⟨G, hC.mul (i4_continuousOn_trilog_kernel.comp hR fun s hs => (hmem s hs).2), ?_⟩
  intro s hs
  have hr := i4P2_scale_ratio_mem hz hp hs
  have hv : R s ∈ Ioo (-1 : ℝ) 1 := ⟨(by norm_num : (-1 : ℝ) < 0).trans hr.1, hr.2⟩
  rw [← dilogI_eq_Li₂ hv]
  unfold G i4TrilogKernel
  rw [ite_eq_right hr.1.ne', ← mul_assoc, show s * (H * X s / Y s) = R s by
    change s * (H * X s / Y s) = s * H * X s / Y s
    ring, mul_div_cancel₀ _ hr.1.ne']

private theorem i4_scale_log_complement_factor {z p : ℝ}
    (hz : z ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) :
    ∃ G : ℝ → ℝ, ContinuousOn G (Icc 0 1) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, i4P2ScaleL z p s = s * G s := by
  let d := 1 - z * (1 - z) / p
  let G (s : ℝ) := z * dilogKer (z * s) + (1 - z) * dilogKer ((1 - z) * s) - d * dilogKer (d * s)
  have hd : d < 1 := sub_lt_self 1 (div_pos (mul_pos hz.1 (sub_pos.mpr hz.2)) hp.1)
  have hc (a : ℝ) (ha : a < 1) : ContinuousOn (fun s => a * dilogKer (a * s)) (Icc 0 1) :=
    (continuousOn_dilogKer.comp (by fun_prop)
      (fun s hs => i4_scale_mul_lt_one ha hs)).const_mul a
  refine ⟨G, ((hc z hz.2).add (hc (1 - z) (sub_lt_self 1 hz.1))).sub (hc d hd), ?_⟩
  intro s hs
  have h (a : ℝ) : log (1 - a * s) = s * (a * dilogKer (a * s)) := by
    by_cases h0 : a = 0
    · simp [h0]
    unfold dilogKer
    rw [ite_eq_right (mul_ne_zero h0 hs.1.ne')]
    field_simp [hs.1.ne']
  change log (1 - z * s) + log (1 - (1 - z) * s) - log (1 - d * s) = _
  rw [h z, h (1 - z), h d]
  unfold G
  ring

private theorem i4_scale_test_log_integrableOn {G : ℝ → ℝ} (hG : ContinuousOn G (Icc 0 1))
    {e : ℝ} (he : e = 0 ∨ e < 0 ∨ 1 < e) :
    IntegrableOn (fun s => i4ScaleTestLog e s * G s) (Ioo 0 1) := by
  rcases he with rfl | he
  · have hh : ContinuousOn G (uIcc 0 1) := by rwa [uIcc_of_le zero_le_one]
    have hi := intervalIntegral.intervalIntegrable_log'.continuousOn_mul hh
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hi
    have e : i4ScaleTestLog 0 = log := by funext s; simp [i4ScaleTestLog]
    simpa only [e, mul_comm] using hi
  · have he0 : e ≠ 0 := by rcases he with he | he <;> linarith
    have hh := (i4_continuousOn_scale_log (i4_scale_pole_parameter he)).mul hG
    have hi := hh.integrableOn_compact (μ := volume) isCompact_Icc
    have ee : i4ScaleTestLog e = fun s => log (1 - 1 / e * s) := by
      funext s
      simp [i4ScaleTestLog, he0]
    rw [ee]
    exact hi.mono_set Ioo_subset_Icc_self

private theorem i4_scale_dilog_lower_tendsto {z p e : ℝ}
    (hz : z ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) (he : e = 0 ∨ e < 0 ∨ 1 < e) :
    Tendsto (fun s => i4ScaleTestLog e s * Li₂ (i4P2ScaleRatio z p s)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨G, hG, eG⟩ := i4_scale_dilog_zero_factors hz hp
  have ha : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (Iio_mem_nhds zero_lt_one)] with s h₀ h₁
    exact ⟨h₀, h₁⟩
  have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 := by
    refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
    exact ha.mono fun _ hs => Ioo_subset_Icc_self hs
  have h := (hG 0 (by norm_num)).mono_left hsub
  have hl : Tendsto (fun s => s * i4ScaleTestLog e s) (𝓝[>] 0) (𝓝 0) := by
    rcases he with rfl | he
    · have hL : Tendsto (fun s : ℝ => s * log s) (𝓝[>] 0) (𝓝 0) := by
        simpa using (Real.continuous_mul_log.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      refine hL.congr fun s => ?_
      simp [i4ScaleTestLog]
    · have he0 : e ≠ 0 := by rcases he with he | he <;> linarith
      have hC := i4_continuousOn_scale_log (i4_scale_pole_parameter he)
      have hh := (hC 0 (by norm_num)).mono_left
        hsub
      have hI : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have h' := hI.mul hh
      rw [zero_mul] at h'
      refine h'.congr fun s => ?_
      simp [i4ScaleTestLog, he0]
  have h' := hl.mul h
  rw [zero_mul] at h'
  refine h'.congr' ?_
  filter_upwards [ha] with s hs
  rw [eG s hs]
  ring

/-- Eliminate the dilogarithm from the scale integrand by integration by parts. -/
theorem i4_scale_dilog_pole_by_parts {z p e : ℝ} (hz : z ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1)
    (he : e = 0 ∨ e < 0 ∨ 1 < e) :
    let d := 1 - z * (1 - z) / p
    (∫ s in Ioo (0 : ℝ) 1, Li₂ (i4P2ScaleRatio z p s) / (s - e)) =
      i4ScaleTestLog e 1 * Li₂ (i4P2ScaleRatio z p 1) +
        ∫ s in Ioo (0 : ℝ) 1, i4ScaleTestLog e s * i4P2ScaleL z p s *
          (1 / s - p / (1 - p * s) + d / (1 - d * s)) := by
  dsimp only
  let d := 1 - z * (1 - z) / p
  let R := i4P2ScaleRatio z p
  let T := i4ScaleTestLog e
  let L := i4P2ScaleL z p
  let F (s : ℝ) := Li₂ (R s) / (s - e)
  let W (s : ℝ) := 1 / s - p / (1 - p * s) + d / (1 - d * s)
  let D (s : ℝ) := T s * L s * W s
  have hd : d < 1 := sub_lt_self 1 (div_pos (mul_pos hz.1 (sub_pos.mpr hz.2)) hp.1)
  obtain ⟨hR, hmem⟩ := i4_scale_ratio_closed hz hp
  have hQ : ContinuousOn (fun s => Li₂ (R s)) (Icc 0 1) :=
    continuousOn_Li₂.comp hR fun s hs =>
      ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (hmem s hs).1.1, (hmem s hs).1.2⟩
  have hF : IntegrableOn F (Ioo 0 1) := by
    rcases he with hh | hh
    · obtain ⟨G, hg, eg⟩ := i4_scale_dilog_zero_factors hz hp
      have hi := (hg.integrableOn_compact (μ := volume) isCompact_Icc).mono_set Ioo_subset_Icc_self
      refine hi.congr_fun ?_ measurableSet_Ioo
      intro s hs
      unfold F
      rw [hh, sub_zero, eg s hs, mul_div_cancel_left₀ _ hs.1.ne']
    · have hc : ContinuousOn F (Icc 0 1) :=
        hQ.div (by fun_prop) fun s hs => sub_ne_zero.mpr (by rcases hh with hh | hh <;>
          linarith [hs.1, hs.2])
      exact (hc.integrableOn_compact (μ := volume) isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hD : IntegrableOn D (Ioo 0 1) := by
    obtain ⟨G, hG, eG⟩ := i4_scale_log_complement_factor hz hp
    let V (s : ℝ) := 1 - s * (p / (1 - p * s)) + s * (d / (1 - d * s))
    have hX : ContinuousOn (fun s => p / (1 - p * s)) (Icc 0 1) :=
      continuousOn_const.div (by fun_prop) fun s hs => (i4_scale_affine_pos hp.2 hs).ne'
    have hY : ContinuousOn (fun s => d / (1 - d * s)) (Icc 0 1) :=
      continuousOn_const.div (by fun_prop) fun s hs => (i4_scale_affine_pos hd hs).ne'
    have hV : ContinuousOn V (Icc 0 1) :=
      (continuousOn_const.sub (continuousOn_id.mul hX)).add (continuousOn_id.mul hY)
    refine (i4_scale_test_log_integrableOn (hG.mul hV) he).congr_fun ?_ measurableSet_Ioo
    intro s hs
    change T s * (G s * V s) = T s * L s * W s
    rw [show L s = s * G s from eG s hs]
    unfold W V
    have hInv : s * (1 / s) = 1 := by field_simp [hs.1.ne']
    linear_combination -(T s * G s) * hInv
  have hu : ContinuousWithinAt (fun s => T s * Li₂ (R s)) (Icc 0 1) 1 := by
    have hT : ContinuousWithinAt T (Icc 0 1) 1 := by
      rcases he with rfl | he
      · have ht : T = log := by funext s; simp [T, i4ScaleTestLog]
        rw [ht]
        exact (continuousAt_log one_ne_zero).continuousWithinAt
      · have he0 : e ≠ 0 := by rcases he with he | he <;> linarith
        have ht : T = fun s => log (1 - (1 / e) * s) := by
          funext s
          simp [T, i4ScaleTestLog, he0]
        rw [ht]
        exact (i4_continuousOn_scale_log (i4_scale_pole_parameter he)) 1 (by norm_num)
    exact hT.mul (hQ 1 (by norm_num))
  have hu' : Tendsto (fun s => T s * Li₂ (R s)) (𝓝[<] 1) (𝓝 (T 1 * Li₂ (R 1))) := by
    refine hu.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_))
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (s := Iio (1 : ℝ)) (Ioi_mem_nhds zero_lt_one)] with s h₁ h₀
    exact ⟨(mem_Ioi.mp h₀).le, (mem_Iio.mp h₁).le⟩
  have hder (s : ℝ) (hs : s ∈ Ioo 0 1) :
      HasDerivAt (fun s => T s * Li₂ (R s)) (F s - D s) s := by
    have h := (i4_scale_test_log_deriv he hs).mul (i4_scale_ratio_deriv hz hp hs)
    refine h.congr_deriv ?_
    change 1 / (s - e) * Li₂ (R s) + T s * (-L s * W s) = _
    unfold F D
    ring
  have hval := ParamHPL.setIntegral_Ioo_deriv zero_lt_one hder (hF.sub hD)
    (i4_scale_dilog_lower_tendsto hz hp he) hu'
  rw [integral_sub hF hD, sub_zero] at hval
  change (∫ s in Ioo (0 : ℝ) 1, F s) = T 1 * Li₂ (R 1) + ∫ s in Ioo (0 : ℝ) 1, D s
  linarith only [hval]

end QED.ThreeLoopE

end
