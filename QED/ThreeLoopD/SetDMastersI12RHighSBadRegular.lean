/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadQreg
public import QED.ThreeLoopD.SetDMastersI12RHighSBadFaceTailAsym
import QED.ThreeLoopD.SetDMastersI12RHighSBadFaceDelta
import QED.ThreeLoopD.SetDMastersI12RHighSBadFaceWeight

/-!
# Set (d), master I₁₂: exact decomposition after the power subtractions

The two subtracted integrals contain the ratio-dependent part of the
homogeneous kernel. All scale-only terms form an explicit beta expression.
-/

public section

open Set MeasureTheory Complex

namespace QED.ThreeLoopD

/-- Homogeneous kernel with the leading large-ratio power removed. -/
@[expose] noncomputable def i12HSBadPhiSub (ε : ℂ) (r : ℝ) : ℂ :=
  i12Phi0 ε r 1 - (2 - 3 * ε) * (r : ℂ) ^ (-3 * ε)

/-- The remaining one-dimensional integral on the fixed-scale face. -/
@[expose] noncomputable def i12HSBadFaceRegular (ε : ℂ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ ε * i12HSBadPhiSub ε r * i12HSFaceTailMoment ε r

/-- The beta and scale-only terms of the regularized decomposition. -/
@[expose] noncomputable def i12HSBadElementary (ε : ℂ) : ℂ :=
  i12HSBeta (2 * ε) (2 * ε) * (2 - 3 * ε) *
      (i12HSBeta (1 - ε) (1 + ε) * (-2 * i12HSBeta (1 - ε) 2 / ε)) +
    i12HSE1 ε + i12HSBeta (1 - ε) (1 - ε) * i12HSE3Closed ε +
    i12HSP (2 * ε - 1) ε * ((2 - 3 * ε) * i12HSBw ε) / ε +
    ((i12H 0 : ℝ) : ℂ) ^ (2 * ε - 1) * ((2 - 3 * ε) * i12HSBw ε) *
      (1 / ε - i12HSBeta ε (1 - ε)) / (2 * ε) +
    ((i12H 0 : ℝ) : ℂ) ^ (2 * ε - 1) * ((2 - 3 * ε) * i12HSBw ε) / (2 * ε ^ 2)

private theorem i12HSBadFaceRegular_eq_tail {ε : ℂ} (hε : ‖ε‖ < 1 / 100) (h0 : 0 < ε.re)
    (h1 : ε.re < 1 / 2) :
    IntegrableOn (fun r : ℝ => (r : ℂ) ^ ε * i12HSBadPhiSub ε r * i12HSFaceTailMoment ε r)
      (Ioi 0) ∧
    (∫ p in i12HSFullRegion \ i12HSReg, i12HSFaceTailMain ε p) =
      i12HSBadFaceRegular ε +
        ((i12H 0 : ℝ) : ℂ) ^ (2 * ε - 1) * ((2 - 3 * ε) * i12HSBw ε) / (2 * ε ^ 2) := by
  let F : ℝ → ℂ := fun r => (r : ℂ) ^ ε * i12Phi0 ε r 1 * i12HSFaceTailMoment ε r
  let G : ℝ → ℂ := fun r => (2 - 3 * ε) * (r : ℂ) ^ (-2 * ε) * i12HSFaceTailMoment ε r
  obtain ⟨hFi, hFv⟩ := i12HSFaceTail_value hε h0
  obtain ⟨hGi, hGv⟩ := i12HSFaceTail_asymptotic_integral h0 h1
  have he : EqOn (fun r => F r - G r)
      (fun r => (r : ℂ) ^ ε * i12HSBadPhiSub ε r * i12HSFaceTailMoment ε r) (Ioi 0) := by
    intro r hr
    have hr' : 0 < r := hr
    have h := cpow_add ε (-3 * ε) (ofReal_ne_zero.mpr hr'.ne')
    rw [show ε + -3 * ε = -2 * ε by ring] at h
    dsimp [F, G, i12HSBadPhiSub]
    rw [h]
    ring
  refine ⟨IntegrableOn.congr_fun (hFi.sub hGi) he measurableSet_Ioi, ?_⟩
  have hv := setIntegral_congr_fun (μ := volume) measurableSet_Ioi he
  have hFi' : IntegrableOn F (Ioi 0) := hFi
  have hGi' : IntegrableOn G (Ioi 0) := hGi
  rw [integral_sub hFi' hGi'] at hv
  change _ - _ = i12HSBadFaceRegular ε at hv
  change _ = (∫ r in Ioi (0 : ℝ), F r) at hFv
  change (∫ r in Ioi (0 : ℝ), G r) = _ at hGv
  linear_combination hv + hFv + hGv

/-- Exact regularized expression on the positive regulator strip. -/
theorem i12HSBadF_eq_regular {ε : ℂ} (hε : ‖ε‖ < 1 / 200) (h0 : 0 < ε.re) :
    i12HSBadF ε = i12HSBadQreg ε + i12HSBadFaceRegular ε + i12HSBadElementary ε := by
  have hε' : ‖ε‖ < 1 / 100 := hε.trans (by norm_num)
  have h1 : ε.re < 1 / 3 := (re_le_norm ε).trans_lt (hε.trans (by norm_num))
  have hQ := (i12HSBadQreg_eq_mellin h0 h1).2
  have hJoin := (i12HSFaceJoin hε' h0).2
  rw [(integral_i12HSFaceDelta h0 h1).2, (integral_i12HSFaceWeight h0 h1).2,
    (i12HSBadFaceRegular_eq_tail hε' h0 (h1.trans (by norm_num))).2] at hJoin
  unfold i12HSBadElementary
  linear_combination i12HSBadF_eq_mellin_faces hε h0 + hQ + hJoin

end QED.ThreeLoopD
