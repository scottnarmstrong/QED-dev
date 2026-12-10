/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2ScalePole
import QED.ThreeLoopE.SetEMastersI4P1ScaleBasic

/-!
# Set (e), master I₄: quadratic scale reduction to simple poles

The part of the photon moment independent of the dilogarithm is quadratic in
the shifted scale offset. For the correction the identity
`(1-r)/(rXY) = 1/(HsX²) - 1/(XY)` separates the double pole, which is
integrated by parts using `QED/ThreeLoopE/SetEMastersI4P2ScalePole.lean`.
-/

@[expose] public section

open MeasureTheory Set Real QED.Polylog

namespace QED.ThreeLoopE

/-- The quadratic polynomial in the shifted logarithmic offset. -/
noncomputable def i4P2ScalePoly (z p s : ℝ) : ℝ :=
  let lo := max 0 (1 - (1 - z) / p)
  let hi := min 1 (z / p)
  let B := i4P2ScaleB z p s
  (hi - lo) * (B ^ 2 + 16) - 2 * B * i4P2SectionLog lo hi + i4P2SectionLogSq lo hi

/-- After integration by parts only simple scale poles and one endpoint remain. -/
noncomputable def i4P2ScaleReduced (z p : ℝ) : ℝ :=
  let K := z * (1 - z)
  let H := K / p
  let X (s : ℝ) := 1 - p * s
  let Y (s : ℝ) := 1 - (1 - H) * s
  let F := i4P2ScaleCorrection z p
  let D := i4P2ScaleCorrectionDeriv z p
  K⁻¹ * ((∫ s in Ioo (0 : ℝ) 1, i4P2ScalePoly z p s / (X s * Y s)) -
    6 * (∫ s in Ioo (0 : ℝ) 1, F s / (X s * Y s)) +
    (6 / H) * ((∫ s in Ioo (0 : ℝ) 1, F s / s) +
      p * (∫ s in Ioo (0 : ℝ) 1, F s / X s) -
      (∫ s in Ioo (0 : ℝ) 1, D s / X s) + F 1 / (1 - p)))

private theorem i4P2_scale_section_expand (z p s A r : ℝ)
    (eA : A + 4 = i4P2ScaleB z p s) (er : r = i4P2ScaleRatio z p s)
    (eL : log (1 - r) = i4P2ScaleL z p s) :
    i4P2SectionValue A r (max 0 (1 - (1 - z) / p)) (min 1 (z / p)) =
      i4P2ScalePoly z p s + 6 * ((1 - r) / r) * i4P2ScaleCorrection z p s := by
  unfold i4P2SectionValue i4P2PhotonValue i4P2ScalePoly i4P2ScaleCorrection
  dsimp only
  rw [eA, eL, ← er]
  ring

private theorem i4P2_scale_prefactor {H s X Y r : ℝ}
    (hH : H ≠ 0) (hs : s ≠ 0) (hX : X ≠ 0) (hY : Y ≠ 0) (er : r = s * H * X / Y) :
    (X * Y)⁻¹ * ((1 - r) / r) = (1 / H) * (1 / (s * X ^ 2)) - 1 / (X * Y) := by
  subst r
  field_simp

private theorem i4P2_radial_split {z p s : ℝ} (hz : z ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1)
    (hs : s ∈ Ioo 0 1) :
    let K := z * (1 - z)
    let H := K / p
    let X := 1 - p * s
    let Y := 1 - (1 - H) * s
    let F := i4P2ScaleCorrection z p s
    i4P2RadialClosed z s p =
      K⁻¹ * (i4P2ScalePoly z p s / (X * Y) - 6 * (F / (X * Y)) + (6 / H) * (F / (s * X ^ 2))) := by
  let K := z * (1 - z)
  let H := K / p
  let X := 1 - p * s
  let Y := 1 - (1 - H) * s
  let N := s * K / p
  let r := i4P2ScaleRatio z p s
  let lo := max 0 (1 - (1 - z) / p)
  let hi := min 1 (z / p)
  have hK : 0 < K := mul_pos hz.1 (sub_pos.mpr hz.2)
  have hH : 0 < H := div_pos hK hp.1
  have hX : 0 < X := i4_scale_affine_pos hp.2 (Ioo_subset_Icc_self hs)
  have hY : 0 < Y := i4_scale_affine_pos (sub_lt_self 1 hH) (Ioo_subset_Icc_self hs)
  have eN : N = s * H := by unfold N H; ring
  have eX : 1 - s * p = X := by unfold X; ring
  have eY : 1 - s + N = Y := by rw [eN]; unfold Y; ring
  have eR : N * X / Y = r := by rw [eN]; rfl
  have eA : log (N ^ 2 * X) + 4 = i4P2ScaleB z p s := by
    rw [eN, log_mul (pow_ne_zero 2 (mul_ne_zero hs.1.ne' hH.ne')) hX.ne', log_pow,
      log_mul hs.1.ne' hH.ne']
    unfold i4P2ScaleB
    push_cast
    ring
  change ((K * (1 - s * p) * (1 - s + N))⁻¹ *
    i4P2SectionValue (log (N ^ 2 * (1 - s * p))) (N * (1 - s * p) / (1 - s + N)) lo hi) = _
  rw [eX, eY, eR, i4P2_scale_section_expand z p s _ _ eA rfl
    (i4P2_scale_log_complement hz hp hs), mul_assoc K X Y, mul_inv, mul_assoc]
  congr 1
  have h := i4P2_scale_prefactor hH.ne' hs.1.ne' hX.ne' hY.ne'
    (show r = s * H * X / Y from rfl)
  simp only [div_eq_mul_inv] at h ⊢
  linear_combination 6 * i4P2ScaleCorrection z p s * h

private theorem i4P2_integrableOn_weight {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1))
    (hg : ContinuousOn g (Icc 0 1)) :
    IntegrableOn (fun s => g s * f s) (Ioo 0 1) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hf ⊢
  exact hf.continuousOn_mul (by rwa [uIcc_of_le zero_le_one])

/-- The logarithmic polynomial has an integrable scale endpoint. -/
theorem i4P2_scale_poly_integrable {z p : ℝ} (hp : p ∈ Ioo 0 1) :
    IntegrableOn (i4P2ScalePoly z p) (Ioo 0 1) := by
  let H := z * (1 - z) / p
  let w := min 1 (z / p) - max 0 (1 - (1 - z) / p)
  let j := i4P2SectionLog (max 0 (1 - (1 - z) / p)) (min 1 (z / p))
  let j₂ := i4P2SectionLogSq (max 0 (1 - (1 - z) / p)) (min 1 (z / p))
  let B₀ (s : ℝ) := 2 * log H + log (1 - p * s) + 4
  have hB : ContinuousOn B₀ (Icc 0 1) :=
    ((i4_continuousOn_scale_log hp.2).const_add (2 * log H)).add_const 4
  let c₀ (s : ℝ) := w * (B₀ s ^ 2 + 16) - 2 * j * B₀ s + j₂
  let c₁ (s : ℝ) := 4 * (w * B₀ s - j)
  have hc₀ : ContinuousOn c₀ (Icc 0 1) :=
    ((((hB.pow 2).add_const 16).const_mul w).sub (hB.const_mul (2 * j))).add_const j₂
  have hc₁ : ContinuousOn c₁ (Icc 0 1) :=
    (((hB.const_mul w).sub (continuousOn_const (c := j))).const_mul 4)
  have hₗ : IntegrableOn log (Ioo (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      intervalIntegral.intervalIntegrable_log'
  have h₂ : IntegrableOn (fun s : ℝ => log s ^ 2) (Ioo 0 1) := by
    simpa only [sq_abs] using ParamHPL.integrableOn_abs_log_pow_Ioo 2
  have hi₀ := (hc₀.integrableOn_compact (μ := volume) isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hi₁ := i4P2_integrableOn_weight hₗ hc₁
  refine IntegrableOn.congr_fun ((hi₀.add hi₁).add (h₂.const_mul (4 * w))) ?_ measurableSet_Ioo
  intro s _
  change c₀ s + c₁ s * log s + (4 * w) * log s ^ 2 = _
  have eB : i4P2ScaleB z p s = 2 * log s + B₀ s := by unfold i4P2ScaleB B₀; ring
  change _ = w * ((i4P2ScaleB z p s) ^ 2 + 16) - 2 * i4P2ScaleB z p s * j + j₂
  rw [eB]
  unfold c₀ c₁
  ring

/-- The scale integral with the double pole removed. -/
theorem i4P2_integral_scale_reduced {z p : ℝ} (hz : z ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) :
    (∫ s in Ioo (0 : ℝ) 1, i4P2RadialClosed z s p) = i4P2ScaleReduced z p := by
  let K := z * (1 - z)
  let H := K / p
  let X (s : ℝ) := 1 - p * s
  let Y (s : ℝ) := 1 - (1 - H) * s
  let F := i4P2ScaleCorrection z p
  have hd : 1 - H < 1 := sub_lt_self 1 (div_pos (mul_pos hz.1 (sub_pos.mpr hz.2)) hp.1)
  have hX := i4_continuousOn_scale_inv hp.2
  have hY := i4_continuousOn_scale_inv hd
  have hXY : ContinuousOn (fun s => (X s * Y s)⁻¹) (Icc 0 1) := by
    rw [show (fun s => (X s * Y s)⁻¹) = fun s => (X s)⁻¹ * (Y s)⁻¹ by
      funext s; exact mul_inv (X s) (Y s)]
    exact hX.mul hY
  obtain ⟨hFs, _, _, _⟩ := i4P2_scale_correction_regular hz hp
  have hF : IntegrableOn F (Ioo 0 1) := by
    refine IntegrableOn.congr_fun (i4P2_integrableOn_weight hFs continuousOn_id) ?_
      measurableSet_Ioo
    intro s hs
    exact mul_div_cancel₀ _ hs.1.ne'
  let g (s : ℝ) := i4P2ScalePoly z p s / (X s * Y s)
  let h (s : ℝ) := 6 * (F s / (X s * Y s))
  let k (s : ℝ) := (6 / H) * (F s / (s * X s ^ 2))
  have hg : IntegrableOn g (Ioo 0 1) := by
    simpa only [g, div_eq_mul_inv, mul_comm] using
      i4P2_integrableOn_weight (i4P2_scale_poly_integrable hp) hXY
  have hh : IntegrableOn h (Ioo 0 1) := by
    apply IntegrableOn.congr_fun ((i4P2_integrableOn_weight hF hXY).const_mul 6)
      _ measurableSet_Ioo
    intro s _
    unfold h
    simp only [div_eq_mul_inv]
    ring
  have hk : IntegrableOn k (Ioo 0 1) := by
    have hc : ContinuousOn (fun s => (X s ^ 2)⁻¹) (Icc 0 1) := by
      have hXi : ContinuousOn (fun s => (X s)⁻¹) (Icc 0 1) := hX
      rw [← show (fun s => (X s)⁻¹) ^ 2 = (fun s => (X s ^ 2)⁻¹) by
        funext s; exact inv_pow (X s) 2]
      exact hXi.pow 2
    apply IntegrableOn.congr_fun ((i4P2_integrableOn_weight hFs hc).const_mul (6 / H))
      _ measurableSet_Ioo
    intro s _
    unfold k F
    simp only [div_eq_mul_inv, mul_inv]
    ring
  calc
    _ = ∫ s in Ioo (0 : ℝ) 1, K⁻¹ * ((g - h) s + k s) :=
      setIntegral_congr_fun measurableSet_Ioo (fun s hs => i4P2_radial_split hz hp hs)
    _ = _ := by
      rw [integral_const_mul, integral_add (hg.sub hh) hk]
      have he : (∫ s in Ioo (0 : ℝ) 1, (g - h) s) =
          (∫ s in Ioo (0 : ℝ) 1, g s) - ∫ s in Ioo (0 : ℝ) 1, h s := integral_sub hg hh
      rw [he]
      dsimp only [h, k, X]
      rw [integral_const_mul, integral_const_mul, i4P2_integral_correction_pole hz hp]
      rfl

/-- The quadratic derivative after the scale integration by parts. -/
theorem i4P2_RadialScaleReduced :
    iteratedDeriv 2 i4PInt 0 =
      ((∫ z in Ioo (0 : ℝ) 1, ∫ p in Ioo (0 : ℝ) 1, i4P2ScaleReduced z p : ℝ) : ℂ) := by
  rw [i4P2_RadialScale]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro z hz
  dsimp only
  exact setIntegral_congr_fun measurableSet_Ioo (fun p hp => i4P2_integral_scale_reduced hz hp)

end QED.ThreeLoopE

end
