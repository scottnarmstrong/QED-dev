/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadUMappedHPL
public import QED.ThreeLoopD.SetDMastersI12RHighSBadUMoments
public import QED.ThreeLoopD.SetDMastersI12RHighSBadKCov

/-!
# Set (d), master I₁₂: bulk subtraction in the scale alphabet

The inverse square-root variable puts each of the first three Taylor
coefficients of the normalized, subtracted inner integral in the same
scale alphabet as the outer kernel.
-/

public section

open Set Real Complex

namespace QED.ThreeLoopD
theorem i12HSBad_WofZ_scale {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSWofZ (i12HSBadKScale x) = (1 - x) / (2 * x) := by
  have hn := hx.1.ne'
  have he : 1 + 4 * i12HSBadKScale x = (x⁻¹) ^ 2 := by
    unfold i12HSBadKScale
    field_simp [hn]
    ring
  unfold i12HSWofZ
  rw [he, Real.sqrt_sq_eq_abs, abs_of_nonneg (inv_nonneg.mpr hx.1.le)]
  field_simp [hn]

private theorem i12HSBad_UMobArg_scale {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadUMobArg (i12HSWofZ (i12HSBadKScale x)) = i12HSBadUArg x := by
  have hp : 0 < 1 + x := by linarith [hx.1]
  rw [i12HSBad_WofZ_scale hx]
  unfold i12HSBadUMobArg i12HSBadUArg
  have h : 0 < 1 + (1 - x) / (2 * x) := by positivity [sub_pos.mpr hx.2, hx.1]
  congr 1
  field_simp [hx.1.ne', hp.ne', h.ne']
  ring_nf
  field_simp [hp.ne']
  ring

private theorem i12HSBad_U_weight_scale {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ((1 + i12HSWofZ (i12HSBadKScale x)) ^ 2)⁻¹ = 4 * x ^ 2 / (1 + x) ^ 2 := by
  have hp : 0 < 1 + x := by linarith [hx.1]
  have hq : (1 + (1 - x) / (2 * x)) = (1 + x) / (2 * x) := by
    field_simp [hx.1.ne']
    ring
  rw [i12HSBad_WofZ_scale hx, hq]
  field_simp [hp.ne', hx.1.ne']
  ring

/-- Rational weight and HPL parts of the zeroth bulk subtraction coefficient. -/
@[expose] noncomputable def i12HSBadUScaleC0 (x : ℝ) : ℝ :=
  4 * x ^ 2 / (1 + x) ^ 2 - 1

/-- Rational weight and HPL parts of the first bulk subtraction coefficient. -/
@[expose] noncomputable def i12HSBadUScaleC1 (x : ℝ) : ℝ :=
  4 * x ^ 2 / (1 + x) ^ 2 *
    (2 + (1 - i12HSBadUArg x) / i12HSBadUArg x * i12HSBadULogHPL x) - 1

/-- Rational weight and HPL parts of the second bulk subtraction coefficient. -/
@[expose] noncomputable def i12HSBadUScaleC2 (x : ℝ) : ℝ :=
  4 * x ^ 2 / (1 + x) ^ 2 *
    (4 + (1 - i12HSBadUArg x) / i12HSBadUArg x *
      (2 * i12HSBadULogHPL x - i12HSBadULogHPL x ^ 2 - i12HSBadULiHPL x)) - 1

theorem i12HSBad_U_scale_coeffs {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    let w := i12HSWofZ (i12HSBadKScale x)
    i12HSU 0 w - 1 = i12HSBadUScaleC0 x ∧ i12HSU 1 w - 1 = i12HSBadUScaleC1 x ∧
      i12HSU 2 w - 1 = i12HSBadUScaleC2 x := by
  have hw : 0 < i12HSWofZ (i12HSBadKScale x) := by
    rw [i12HSBad_WofZ_scale hx]
    exact div_pos (sub_pos.mpr hx.2) (by positivity [hx.1])
  dsimp only
  constructor
  · rw [i12HSU_zero hw.le, i12HSBad_U_weight_scale hx, i12HSBadUScaleC0]
  constructor
  · rw [i12HSU_one_eq_mobius_closed hw]
    rw [i12HSBad_U_weight_scale hx, i12HSBad_UMobArg_scale hx, i12HSBadULogHPL_eq hx,
      i12HSBadUScaleC1]
  · rw [i12HSU_two_eq_mobius_closed hw]
    rw [i12HSBad_U_weight_scale hx, i12HSBad_UMobArg_scale hx, i12HSBadULogHPL_eq hx,
      i12HSBadULiHPL_eq hx, i12HSBadUScaleC2]

end QED.ThreeLoopD
