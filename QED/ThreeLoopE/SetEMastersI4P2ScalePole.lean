/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2ScaleCorrection
import QED.ThreeLoopE.SetEMastersI4P2ScaleLogSq
import QED.ThreeLoopE.SetEMastersI4P1ScaleBasic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Set (e), master I₄: integrating the quadratic double pole by parts

The divided logarithm and dilogarithm have continuous extensions at scale zero.
The quadratic correction is therefore a scale times an integrable logarithm.
This supplies the zero boundary value in integration by parts.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology QED.Polylog
open QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

private theorem i4_scale_ratio_closed_mem {z p s : ℝ} (hz : z ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1)
    (hs : s ∈ Icc 0 1) : i4P2ScaleRatio z p s ∈ Icc 0 1 ∧ i4P2ScaleRatio z p s < 1 := by
  let H := z * (1 - z) / p
  let d := 1 - H
  have hH : 0 < H := div_pos (mul_pos hz.1 (sub_pos.mpr hz.2)) hp.1
  have hX := i4_scale_affine_pos hp.2 hs
  have hY := i4_scale_affine_pos (sub_lt_self 1 hH) hs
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

private theorem i4_integrableOn_cont_add_log {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) :
    IntegrableOn (fun s => f s + g s * log s) (Ioo 0 1) := by
  have hf' := (hf.integrableOn_compact (μ := volume) isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hg' : ContinuousOn g (uIcc 0 1) := by rwa [uIcc_of_le zero_le_one]
  have hi := intervalIntegral.intervalIntegrable_log'.continuousOn_mul hg'
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hi
  exact hf'.add hi

private theorem i4_tendsto_scale_mul_cont_add_log {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) :
    Tendsto (fun s => s * (f s + g s * log s)) (𝓝[>] 0) (𝓝 0) := by
  have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 := by
    refine le_inf nhdsWithin_le_nhds ?_
    apply le_principal_iff.mpr
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (Iio_mem_nhds zero_lt_one)] with s h0 h1
    exact ⟨(mem_Ioi.mp h0).le, (mem_Iio.mp h1).le⟩
  have hfc := (hf 0 (by norm_num)).mono_left hsub
  have hgc := (hg 0 (by norm_num)).mono_left hsub
  have hlog : Tendsto (fun x : ℝ => x * log x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_mul_log.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hId : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (hId.mul hfc).add (hgc.mul hlog)
  simp only [zero_mul, mul_zero, add_zero] at h
  exact h.congr fun s => by ring

/-- The correction vanishes at zero and has integrable divided value and derivative. -/
theorem i4P2_scale_correction_regular {z p : ℝ} (hz : z ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) :
    let F := i4P2ScaleCorrection z p
    let D := i4P2ScaleCorrectionDeriv z p
    IntegrableOn (fun s => F s / s) (Ioo 0 1) ∧ IntegrableOn D (Ioo 0 1) ∧
      Tendsto F (𝓝[>] 0) (𝓝 0) ∧ ContinuousWithinAt F (Icc 0 1) 1 := by
  dsimp only
  let H := z * (1 - z) / p
  let d := 1 - H
  let w := min 1 (z / p) - max 0 (1 - (1 - z) / p)
  let j := i4P2SectionLog (max 0 (1 - (1 - z) / p)) (min 1 (z / p))
  let X (s : ℝ) := 1 - p * s
  let Y (s : ℝ) := 1 - d * s
  let r := i4P2ScaleRatio z p
  let L := i4P2ScaleL z p
  let B₀ (s : ℝ) := 2 * log H + log (X s) + 4
  let L₁ (s : ℝ) := -z / (1 - z * s) - (1 - z) / (1 - (1 - z) * s) + d / Y s
  let L₀ (s : ℝ) := z * dilogKer (z * s) + (1 - z) * dilogKer ((1 - z) * s) -
    d * dilogKer (d * s)
  let Q₀ (s : ℝ) := (H * X s / Y s) * i4TrilogKernel (r s)
  have hc : 1 - z < 1 := sub_lt_self 1 hz.1
  have hd : d < 1 := sub_lt_self 1 (div_pos (mul_pos hz.1 (sub_pos.mpr hz.2)) hp.1)
  have hX (s : ℝ) (hs : s ∈ Icc 0 1) : 0 < X s := i4_scale_affine_pos hp.2 hs
  have hY (s : ℝ) (hs : s ∈ Icc 0 1) : 0 < Y s := i4_scale_affine_pos hd hs
  have hB₀ : ContinuousOn B₀ (Icc 0 1) :=
    ((i4_continuousOn_scale_log hp.2).const_add (2 * log H)).add_const 4
  have hL : ContinuousOn L (Icc 0 1) :=
    ((i4_continuousOn_scale_log hz.2).add (i4_continuousOn_scale_log hc)).sub
      (i4_continuousOn_scale_log hd)
  have hR : ContinuousOn r (Icc 0 1) := by
    unfold r i4P2ScaleRatio
    dsimp only
    exact (by fun_prop : ContinuousOn (fun s : ℝ => s * H * X s) (Icc 0 1)).div
      (by fun_prop) (fun s hs => (hY s hs).ne')
  have hL₁ : ContinuousOn L₁ (Icc 0 1) := by
    exact ((continuousOn_const.div (by fun_prop)
      (fun s hs => (i4_scale_affine_pos hz.2 hs).ne')).sub
      (continuousOn_const.div (by fun_prop)
        (fun s hs => (i4_scale_affine_pos hc hs).ne'))).add
      (continuousOn_const.div (by unfold Y; fun_prop) fun s hs => (hY s hs).ne')
  have hker (a : ℝ) (ha : a < 1) : ContinuousOn (fun s => a * dilogKer (a * s)) (Icc 0 1) :=
    (continuousOn_dilogKer.comp (by fun_prop)
      (fun s hs => i4_scale_mul_lt_one ha hs)).const_mul a
  have hL₀ : ContinuousOn L₀ (Icc 0 1) :=
    ((hker z hz.2).add (hker (1 - z) hc)).sub (hker d hd)
  have hQ₀ : ContinuousOn Q₀ (Icc 0 1) := by
    have hc₁ : ContinuousOn (fun s : ℝ => H * X s / Y s) (Icc 0 1) :=
      (by unfold X; fun_prop : ContinuousOn (fun s : ℝ => H * X s) (Icc 0 1)).div
        (by unfold Y; fun_prop) (fun s hs => (hY s hs).ne')
    exact hc₁.mul (i4_continuousOn_trilog_kernel.comp hR fun s hs =>
      (i4_scale_ratio_closed_mem hz hp hs).2)
  have eL (s : ℝ) (hs : s ∈ Ioo 0 1) : L s = s * L₀ s := by
    have he (a : ℝ) : log (1 - a * s) = s * (a * dilogKer (a * s)) := by
      by_cases ha : a = 0
      · simp [ha]
      unfold dilogKer
      rw [ite_eq_right (mul_ne_zero ha hs.1.ne')]
      field_simp [hs.1.ne']
    change log (1 - z * s) + log (1 - (1 - z) * s) - log (1 - d * s) = _
    rw [he z, he (1 - z), he d]
    unfold L₀
    ring
  have eQ (s : ℝ) (hs : s ∈ Ioo 0 1) : Li₂ (r s) = s * Q₀ s := by
    have hr := i4P2_scale_ratio_mem hz hp hs
    have hI : r s ∈ Ioo (-1 : ℝ) 1 := ⟨(by norm_num : (-1 : ℝ) < 0).trans hr.1, hr.2⟩
    rw [← dilogI_eq_Li₂ hI]
    unfold Q₀ i4TrilogKernel
    rw [ite_eq_right hr.1.ne']
    have er : s * (H * X s / Y s) = r s := by
      unfold r i4P2ScaleRatio
      change s * (H * X s / Y s) = s * H * X s / Y s
      ring
    rw [← mul_assoc, er, mul_div_cancel₀ _ hr.1.ne']
  let F₀ (s : ℝ) := (w * B₀ s - j - 2 * w * L s) * L₀ s - w * Q₀ s
  let F₁ (s : ℝ) := 2 * w * L₀ s
  let D₀ (s : ℝ) := 3 * w * L₀ s + w * L s * (-2 * p / X s + d / Y s) +
    (w * B₀ s - j - 4 * w * L s) * L₁ s
  let D₁ (s : ℝ) := 2 * w * L₁ s
  have eF (s : ℝ) (hs : s ∈ Ioo 0 1) :
      i4P2ScaleCorrection z p s = s * (F₀ s + F₁ s * log s) := by
    change (w * i4P2ScaleB z p s - j) * L s - 2 * w * L s ^ 2 - w * Li₂ (r s) = _
    unfold F₀ F₁
    rw [eQ s hs]
    have hB : i4P2ScaleB z p s = 2 * log s + B₀ s := by unfold i4P2ScaleB B₀; ring
    rw [hB, eL s hs]
    ring
  have eD (s : ℝ) (hs : s ∈ Ioo 0 1) :
      i4P2ScaleCorrectionDeriv z p s = D₀ s + D₁ s * log s := by
    change w * L s * (3 / s - 2 * p / X s + d / Y s) +
      (w * i4P2ScaleB z p s - j - 4 * w * L s) * L₁ s = _
    have hB : i4P2ScaleB z p s = 2 * log s + B₀ s := by unfold i4P2ScaleB B₀; ring
    rw [hB]
    unfold D₀ D₁
    rw [eL s hs]
    field_simp [hs.1.ne']
    ring
  have hF₀ : ContinuousOn F₀ (Icc 0 1) :=
    ((((hB₀.const_mul w).sub (continuousOn_const (c := j))).sub (hL.const_mul (2 * w))).mul hL₀).sub
      (hQ₀.const_mul w)
  have hF₁ : ContinuousOn F₁ (Icc 0 1) := hL₀.const_mul (2 * w)
  have hD₀ : ContinuousOn D₀ (Icc 0 1) :=
    ((hL₀.const_mul (3 * w)).add ((hL.const_mul w).mul
      ((continuousOn_const.div (by unfold X; fun_prop) (fun s hs => (hX s hs).ne')).add
        (continuousOn_const.div (by unfold Y; fun_prop) (fun s hs => (hY s hs).ne'))))).add
      ((((hB₀.const_mul w).sub (continuousOn_const (c := j))).sub (hL.const_mul (4 * w))).mul hL₁)
  have hD₁ : ContinuousOn D₁ (Icc 0 1) := hL₁.const_mul (2 * w)
  refine ⟨(i4_integrableOn_cont_add_log hF₀ hF₁).congr_fun ?_ measurableSet_Ioo,
    (i4_integrableOn_cont_add_log hD₀ hD₁).congr_fun (fun s hs => (eD s hs).symm)
      measurableSet_Ioo, ?_, ?_⟩
  · intro s hs
    dsimp only
    rw [eF s hs, mul_div_cancel_left₀ _ hs.1.ne']
  · refine (i4_tendsto_scale_mul_cont_add_log hF₀ hF₁).congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (Iio_mem_nhds zero_lt_one)] with s h0 h1
    exact (eF s ⟨h0, h1⟩).symm
  · have hB : ContinuousWithinAt (i4P2ScaleB z p) (Icc 0 1) 1 := by
      have hh : ContinuousWithinAt log (Icc 0 1) 1 :=
        (continuousAt_log one_ne_zero).continuousWithinAt
      have e : i4P2ScaleB z p = fun s => 2 * log s + B₀ s := by
        funext s; unfold i4P2ScaleB B₀; ring
      rw [e]
      exact (hh.const_mul 2).add (hB₀ 1 (by norm_num))
    have hLi : ContinuousOn (fun s => Li₂ (r s)) (Icc 0 1) :=
      continuousOn_Li₂.comp hR fun s hs =>
        ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (i4_scale_ratio_closed_mem hz hp hs).1.1,
          (i4_scale_ratio_closed_mem hz hp hs).1.2⟩
    have hLc := hL 1 (by norm_num)
    exact ((((hB.const_mul w).sub_const j).mul hLc).sub ((hLc.pow 2).const_mul (2 * w))).sub
      ((hLi 1 (by norm_num)).const_mul w)

private theorem i4_integrableOn_mul_cont {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1))
    (hg : ContinuousOn g (Icc 0 1)) :
    IntegrableOn (fun s => g s * f s) (Ioo 0 1) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hf ⊢
  exact hf.continuousOn_mul (by rwa [uIcc_of_le zero_le_one])

private theorem i4_quadratic_pole_pf {s X p F : ℝ} (hs : s ≠ 0) (hX : X ≠ 0)
    (h : X ^ 2 + s * p * X + s * p = 1) :
    F / (s * X ^ 2) = F / s + p * (F / X) + p * (F / X ^ 2) := by
  field_simp
  linear_combination -F * h

/-- The integrated quadratic double pole in the electron scale. -/
theorem i4P2_integral_correction_pole {z p : ℝ} (hz : z ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) :
    let F := i4P2ScaleCorrection z p
    let D := i4P2ScaleCorrectionDeriv z p
    (∫ s in Ioo (0 : ℝ) 1, F s / (s * (1 - p * s) ^ 2)) =
      (∫ s in Ioo (0 : ℝ) 1, F s / s) +
        p * (∫ s in Ioo (0 : ℝ) 1, F s / (1 - p * s)) -
        (∫ s in Ioo (0 : ℝ) 1, D s / (1 - p * s)) + F 1 / (1 - p) := by
  dsimp only
  let F := i4P2ScaleCorrection z p
  let D := i4P2ScaleCorrectionDeriv z p
  let X (s : ℝ) := 1 - p * s
  obtain ⟨hFs, hD, hFz, hF₁⟩ := i4P2_scale_correction_regular hz hp
  have hX (s : ℝ) (hs : s ∈ Icc 0 1) : 0 < X s := i4_scale_affine_pos hp.2 hs
  have hXc : Continuous X := by unfold X; fun_prop
  have hXi : ContinuousOn (fun s => (X s)⁻¹) (Icc 0 1) :=
    i4_continuousOn_scale_inv hp.2
  have hFi : IntegrableOn F (Ioo 0 1) := by
    refine (i4_integrableOn_mul_cont hFs continuousOn_id).congr_fun ?_ measurableSet_Ioo
    intro s hs
    dsimp only
    exact mul_div_cancel₀ _ hs.1.ne'
  have hFX : IntegrableOn (fun s => F s / X s) (Ioo 0 1) := by
    simpa only [div_eq_mul_inv, mul_comm] using i4_integrableOn_mul_cont hFi hXi
  have hFX2 : IntegrableOn (fun s => F s / X s ^ 2) (Ioo 0 1) := by
    simpa only [div_eq_mul_inv, inv_pow, mul_comm, Pi.pow_apply] using
      i4_integrableOn_mul_cont hFi (hXi.pow 2)
  have hDX : IntegrableOn (fun s => D s / X s) (Ioo 0 1) := by
    simpa only [div_eq_mul_inv, mul_comm] using i4_integrableOn_mul_cont hD hXi
  have hder (s : ℝ) (hs : s ∈ Ioo 0 1) :
      HasDerivAt (fun s => F s / X s) (D s / X s + p * (F s / X s ^ 2)) s := by
    have hx : HasDerivAt X (-p) s := by
      simpa only [mul_one] using ((hasDerivAt_id' s).const_mul p).const_sub 1
    have hh := (i4_hasDerivAt_quadratic_scale_correction hz hp hs).div hx
      (hX s (Ioo_subset_Icc_self hs)).ne'
    refine hh.congr_deriv ?_
    change (D s * X s - F s * -p) / X s ^ 2 = _
    field_simp [(hX s (Ioo_subset_Icc_self hs)).ne']
    ring
  have h0 : Tendsto (fun s => F s / X s) (𝓝[>] 0) (𝓝 0) := by
    have h := hFz.div ((hXc.tendsto 0).mono_left nhdsWithin_le_nhds)
      (by simp [X])
    simpa only [zero_div, Pi.div_def] using h
  have h1 : Tendsto (fun s => F s / X s) (𝓝[<] 1) (𝓝 (F 1 / (1 - p))) := by
    have eX : X 1 = 1 - p := by simp [X]
    rw [← eX]
    change Tendsto (F / X) (𝓝[<] 1) (𝓝 ((F / X) 1))
    apply (hF₁.div hXc.continuousAt.continuousWithinAt (hX 1 (by norm_num)).ne').mono_left
    refine le_inf nhdsWithin_le_nhds ?_
    apply le_principal_iff.mpr
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (s := Iio (1 : ℝ)) (Ioi_mem_nhds zero_lt_one)] with s h1 h0
    exact ⟨(mem_Ioi.mp h0).le, (mem_Iio.mp h1).le⟩
  have hpole := QED.Polylog.ParamHPL.setIntegral_Ioo_deriv zero_lt_one hder
    (hDX.add (hFX2.const_mul p)) h0 h1
  rw [integral_add hDX (hFX2.const_mul p), integral_const_mul, sub_zero] at hpole
  let g (s : ℝ) := F s / s
  let h (s : ℝ) := p * (F s / X s)
  let k (s : ℝ) := p * (F s / X s ^ 2)
  change (∫ s in Ioo (0 : ℝ) 1, F s / (s * X s ^ 2)) =
    (∫ s in Ioo (0 : ℝ) 1, g s) + p * (∫ s in Ioo (0 : ℝ) 1, F s / X s) -
      (∫ s in Ioo (0 : ℝ) 1, D s / X s) + F 1 / (1 - p)
  calc
    _ = ∫ s in Ioo (0 : ℝ) 1, (g + h) s + k s := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      exact i4_quadratic_pole_pf hs.1.ne' (hX s (Ioo_subset_Icc_self hs)).ne'
        (by unfold X; ring)
    _ = _ := by
      have hh : IntegrableOn h (Ioo 0 1) := hFX.const_mul p
      have hk : IntegrableOn k (Ioo 0 1) := hFX2.const_mul p
      have hg : IntegrableOn g (Ioo 0 1) := hFs
      have e : (∫ s in Ioo (0 : ℝ) 1, (g + h) s + k s) =
          (∫ s in Ioo (0 : ℝ) 1, g s) + (∫ s in Ioo (0 : ℝ) 1, h s) +
            (∫ s in Ioo (0 : ℝ) 1, k s) :=
        (integral_add (hg.add hh) hk).trans
          (congrArg (· + (∫ s in Ioo (0 : ℝ) 1, k s)) (integral_add hg hh))
      rw [e]
      dsimp only [h, k]
      rw [integral_const_mul, integral_const_mul]
      linarith only [hpole]

end QED.ThreeLoopE

end
