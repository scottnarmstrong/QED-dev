/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadKODE
public import QED.ThreeLoopD.SetDMastersI12RHighSBadKBeta

/-!
# Set (d), master I₁₂: first-order system for the beta moment

A linear combination of the scale derivative and the central moment
has derivative proportional to the regulator and the three harmonic
polylogarithm letters. The initial values at scale zero are explicit.
-/

public section

open Set MeasureTheory Complex

namespace QED.ThreeLoopD

/-- The central moment normalized by its value at zero scale. -/
@[expose] noncomputable def i12HSBadKF (ε : ℂ) (x : ℝ) : ℂ :=
  i12HSBadKMoment ε x / i12HSBadKBase ε

/-- The second component of the first-order system. -/
@[expose] noncomputable def i12HSBadKS (ε : ℂ) (x : ℝ) : ℂ :=
  (i12HSBadKUnit x : ℂ) * i12HSBadKMomentSlope ε x / (ε * i12HSBadKBase ε) -
    6 * (x : ℂ) * i12HSBadKF ε x

/-- The second component divided by scale, with its removable value filled in. -/
@[expose] noncomputable def i12HSBadKRatio (ε : ℂ) (x : ℝ) : ℂ :=
  (6 * (i12HSBadKUnit x : ℂ)) * i12HSBadKMomentN (2 * ε - 1) (-3 * ε - 1) 2 x /
    i12HSBadKBase ε - 6 * i12HSBadKF ε x

theorem i12HSBadKBase_ne_zero {ε : ℂ} (h0 : 0 < ε.re) : i12HSBadKBase ε ≠ 0 := by
  have ha : 0 < (2 * ε).re := by simp; linarith
  have hb : 0 < ((1 / 2 : ℂ) + 2 * ε).re := by simp; linarith
  unfold i12HSBadKBase
  rw [integral_i12HSBadKWeight (by simp; linarith), sub_add_cancel, i12HSBeta]
  exact div_ne_zero (div_ne_zero
    (mul_ne_zero (Gamma_ne_zero_of_re_pos (by norm_num)) (Gamma_ne_zero_of_re_pos ha))
      (Gamma_ne_zero_of_re_pos hb)) (by norm_num)

private theorem i12HSBadK_reg_ne_zero {ε : ℂ} (h0 : 0 < ε.re) : ε ≠ 0 :=
  fun h => by rw [h, zero_re] at h0; exact (lt_irrefl _ h0)

theorem i12HSBadKF_zero {ε : ℂ} (h0 : 0 < ε.re) : i12HSBadKF ε 0 = 1 := by
  unfold i12HSBadKF i12HSBadKMoment i12HSBadKPower i12HSBadKQuadratic
  simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul, sub_zero, ofReal_one,
    one_cpow, mul_one]
  change i12HSBadKBase ε / i12HSBadKBase ε = 1
  exact div_self (i12HSBadKBase_ne_zero h0)

theorem i12HSBadKS_zero (ε : ℂ) : i12HSBadKS ε 0 = 0 := by
  unfold i12HSBadKS i12HSBadKMomentSlope
  simp

theorem i12HSBadKS_eq_ratio {ε : ℂ} (h0 : 0 < ε.re) (x : ℝ) :
    i12HSBadKS ε x = (x : ℂ) * i12HSBadKRatio ε x := by
  have he := i12HSBadK_reg_ne_zero h0
  have hB := i12HSBadKBase_ne_zero h0
  unfold i12HSBadKS i12HSBadKRatio i12HSBadKMomentSlope i12HSBadKMomentN
  simp only [ofReal_pow]
  field_simp
  ring

theorem hasDerivAt_i12HSBadKF_div {ε : ℂ} (h0 : 0 < ε.re) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (i12HSBadKF ε) (i12HSBadKMomentSlope ε x / i12HSBadKBase ε) x := by
  exact (hasDerivAt_i12HSBadKMoment h0 hx).div_const (i12HSBadKBase ε)

theorem continuousAt_i12HSBadKRatio {ε : ℂ} (h0 : 0 < ε.re) {x : ℝ} (hx : |x| < 1) :
    ContinuousAt (i12HSBadKRatio ε) x := by
  have hM := (hasDerivAt_i12HSBadKMomentN (b := 2 * ε - 1)
    (by simp; linarith) (-3 * ε - 1) 2 hx).continuousAt
  have hf := (hasDerivAt_i12HSBadKF_div h0 hx).continuousAt
  have hu : ContinuousAt (fun y => (i12HSBadKUnit y : ℂ)) x := by
    unfold i12HSBadKUnit
    fun_prop
  unfold i12HSBadKRatio
  exact ((hu.const_mul 6).mul hM).div_const _ |>.sub (hf.const_mul 6)

private theorem i12HSBadKCanonical_rhs {ε : ℂ} (h0 : 0 < ε.re) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    ε * (i12HSBadKS ε x + 6 * (x : ℂ) * i12HSBadKF ε x) / (i12HSBadKUnit x : ℂ) =
      i12HSBadKMomentSlope ε x / i12HSBadKBase ε := by
  have hε := i12HSBadK_reg_ne_zero h0
  have hB := i12HSBadKBase_ne_zero h0
  have hq := ofReal_ne_zero.mpr (i12HSBadKUnit_pos hx).ne'
  unfold i12HSBadKS
  rw [sub_add_cancel]
  field_simp

/-- The first row of the first-order system in the regulator. -/
theorem hasDerivAt_i12HSBadKF {ε : ℂ} (h0 : 0 < ε.re) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (i12HSBadKF ε)
      (ε * (i12HSBadKS ε x + 6 * (x : ℂ) * i12HSBadKF ε x) / (i12HSBadKUnit x : ℂ)) x := by
  rw [i12HSBadKCanonical_rhs h0 hx]
  exact hasDerivAt_i12HSBadKF_div h0 (by rw [abs_of_pos hx.1]; exact hx.2)

private theorem hasDerivAt_i12HSBadKS_div {ε : ℂ} (h0 : 0 < ε.re) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (i12HSBadKS ε)
      (-4 / (x : ℂ) * (i12HSBadKMomentSlope ε x / i12HSBadKBase ε)) x := by
  have hε := i12HSBadK_reg_ne_zero h0
  have hB := i12HSBadKBase_ne_zero h0
  have hq := ofReal_ne_zero.mpr (i12HSBadKUnit_pos hx).ne'
  have hxC := ofReal_ne_zero.mpr hx.1.ne'
  have hX : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2
  have dq := i12HSBad_hasDerivAt_cpow_real (i12HSBadKUnit_hasDerivAt x)
    (i12HSBadKUnit_pos hx) 1
  simp only [cpow_one, sub_self, cpow_zero, mul_one, ofReal_neg, ofReal_mul, ofReal_ofNat] at dq
  have dN := hasDerivAt_i12HSBadKMomentSlope h0 hx
  have dF := hasDerivAt_i12HSBadKF_div h0 hX
  have dx : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have dS := ((dq.mul dN).div_const (ε * i12HSBadKBase ε)).sub ((dx.const_mul 6).mul dF)
  apply dS.congr_deriv
  unfold i12HSBadKF
  field_simp
  ring

/-- The second row of the first-order system in the regulator. -/
theorem hasDerivAt_i12HSBadKS {ε : ℂ} (h0 : 0 < ε.re) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (i12HSBadKS ε)
      (-4 / (x : ℂ) *
        (ε * (i12HSBadKS ε x + 6 * (x : ℂ) * i12HSBadKF ε x) / (i12HSBadKUnit x : ℂ))) x := by
  rw [i12HSBadKCanonical_rhs h0 hx]
  exact hasDerivAt_i12HSBadKS_div h0 hx

end QED.ThreeLoopD
