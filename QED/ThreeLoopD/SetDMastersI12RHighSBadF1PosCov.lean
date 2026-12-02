/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadR1Fubini
import QED.DimReg.BetaPrime

/-!
# Set (d), master I₁₂: a square representation of the positive kernel

At fixed (z>0), the variable (x=u-z(1-u)^2) maps the support of
the positive kernel onto ((0,1)). This puts its (z=0) subtraction
on the same integration domain as the original kernel.
-/

public section

open Set MeasureTheory Complex

namespace QED.ThreeLoopD

/-- Bounded form of the positive inverse of the quadratic coordinate. -/
@[expose] noncomputable def i12HSF1PosT (z x : ℝ) : ℝ :=
  let w := i12HSWofZ (z * (1 - x))
  w / (1 + w)

/-- The positive kernel in the coordinate (x=u-z(1-u)^2). -/
@[expose] noncomputable def i12HSF1PosDensity (ε : ℂ) (z x : ℝ) : ℂ :=
  let t := i12HSF1PosT z x
  (x : ℂ) ^ (-ε) * ((1 - t : ℝ) : ℂ) ^ (3 - 2 * ε) / ((1 + t : ℝ) : ℂ)

private theorem i12HSF1PosT_eq (z u : ℝ) (hz : 0 ≤ z) (hu : u ≤ 1) :
    i12HSF1PosT z (u - z * (1 - u) ^ 2) = z * (1 - u) / (1 + z * (1 - u)) := by
  let y := z * (1 - u)
  have hy : 0 ≤ y := mul_nonneg hz (sub_nonneg.mpr hu)
  have he : z * (1 - (u - z * (1 - u) ^ 2)) = y * (1 + y) := by dsimp [y]; ring
  have hp := mul_nonneg hy (by linarith : 0 ≤ 1 + y)
  let w := i12HSWofZ (y * (1 + y))
  have hw : 0 ≤ w := i12HSWofZ_nonneg hp
  have hv : w * (1 + w) = y * (1 + y) := i12HSWofZ_mul_one_add hp
  have hw' : w = y := by
    have h : (w - y) * (1 + w + y) = 0 := by linear_combination hv
    have hn : 1 + w + y ≠ 0 := by positivity
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · exact (hn h).elim
  unfold i12HSF1PosT
  rw [he]
  change w / (1 + w) = y / (1 + y)
  rw [hw']

private theorem i12HSF1PosDensity_point (ε : ℂ) {z u : ℝ} (hz : 0 ≤ z) (hu : u ≤ 1) :
    (1 + 2 * z * (1 - u) : ℝ) • i12HSF1PosDensity ε z (u - z * (1 - u) ^ 2) =
      i12HSURaw ε z u := by
  let y := z * (1 - u)
  have hy : 0 ≤ y := mul_nonneg hz (sub_nonneg.mpr hu)
  have hp : 0 < 1 + y := by positivity
  have hd : 0 < 1 + 2 * y := by positivity
  have h1 : 1 - y / (1 + y) = (1 + y)⁻¹ := by
    field_simp
    ring
  have h2 : 1 + y / (1 + y) = (1 + 2 * y) / (1 + y) := by
    field_simp
    ring
  rw [i12HSF1PosDensity, i12HSF1PosT_eq z u hz hu]
  change (1 + 2 * z * (1 - u) : ℝ) •
    (_ * ((1 - y / (1 + y) : ℝ) : ℂ) ^ (3 - 2 * ε) /
        ((1 + y / (1 + y) : ℝ) : ℂ)) = _
  rw [show 1 + 2 * z * (1 - u) = 1 + 2 * y by dsimp [y]; ring, h1, h2,
    DimReg.ofReal_inv_cpow hp, Complex.real_smul, ofReal_div]
  unfold i12HSURaw
  change _ = ((1 + y : ℝ) : ℂ) ^ (2 * ε - 2) * _
  have hn := ofReal_ne_zero.mpr hp.ne'
  have hn' := ofReal_ne_zero.mpr hd.ne'
  rw [show -(3 - 2 * ε) = 2 * ε - 2 - 1 by ring, cpow_sub _ _ hn, cpow_one]
  field_simp

/-- Positive inner kernel after transport to a fixed unit interval. -/
theorem i12HSUParam_eq_positive_density (ε : ℂ) {z : ℝ} (hz : 0 ≤ z) :
    i12HSUParam ε (i12HSWofZ z) =
      ∫ x in Ioo (0 : ℝ) 1, i12HSF1PosDensity ε z x := by
  let w := i12HSWofZ z
  let a := w / (1 + w)
  let f : ℝ → ℝ := fun u => u - z * (1 - u) ^ 2
  have hw : 0 ≤ w := i12HSWofZ_nonneg hz
  have hw₁ : 0 < 1 + w := by positivity
  have ha : a < 1 := (div_lt_one hw₁).2 (by linarith)
  have hza : f a = 0 := by
    have h := i12HSWofZ_mul_one_add hz
    change w * (1 + w) = z at h
    dsimp [f, a]
    rw [← h]
    field_simp
    ring
  have hfa : f 1 = 1 := by simp [f]
  have hfm : StrictMonoOn f (Icc a 1) := by
    intro u hu v hv huv
    have h1 : 0 ≤ 1 - v := sub_nonneg.mpr hv.2
    have h2 : 1 - v ≤ 1 - u := sub_le_sub_left huv.le 1
    have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1 h2 2) hz
    dsimp [f]
    linarith
  have hfc : Continuous f := by unfold f; fun_prop
  have himg : f '' Ioo a 1 = Ioo 0 1 := by
    rw [hfc.continuousOn.image_Ioo_of_strictMonoOn ha.le hfm, hza, hfa]
  have hd : ∀ u ∈ Ioo a 1, HasDerivWithinAt f (1 + 2 * z * (1 - u)) (Ioo a 1) u := by
    intro u _
    have h := (hasDerivAt_id u).sub ((((hasDerivAt_id u).const_sub 1).pow 2).const_mul z)
    exact (h.congr_deriv (by dsimp; ring)).hasDerivWithinAt
  have hi := (hfm.mono Ioo_subset_Icc_self).injOn
  rw [i12HSUParam_eq_raw ε hw, i12HSWofZ_mul_one_add hz, ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hi]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  have h : 0 ≤ 1 + 2 * z * (1 - u) := by
    have := sub_nonneg.mpr hu.2.le
    positivity
  dsimp only [f]
  rw [abs_of_nonneg h]
  exact (i12HSF1PosDensity_point ε hz hu.2.le).symm

end QED.ThreeLoopD
