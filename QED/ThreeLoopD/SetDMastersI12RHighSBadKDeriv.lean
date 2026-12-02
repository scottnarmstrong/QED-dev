/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadKMoments
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Set (d), master I₁₂: scale derivatives of the central quadratic moment

On each closed subinterval of ((-1,1)) the quadratic base stays away
from zero. The first and second scale derivatives are angular moments
with shifted powers of that base.
-/

public section

open Set Filter MeasureTheory Complex
open scoped Topology

namespace QED.ThreeLoopD

/-- The quadratic beta moment with an additional angular power. -/
@[expose] noncomputable def i12HSBadKMomentN (b a : ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  ∫ σ in Ioo (0 : ℝ) 1, (σ : ℂ) ^ n * i12HSBadKWeight b σ * i12HSBadKPower a x σ

theorem i12HSBadKQuadratic_lower {x σ T : ℝ} (hx : |x| ≤ T) (hs : σ ∈ Ioo (0 : ℝ) 1) :
    1 - T ^ 2 ≤ i12HSBadKQuadratic x σ ∧ i12HSBadKQuadratic x σ ≤ 1 := by
  have hx2 := sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
  have hs2 : σ ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
  unfold i12HSBadKQuadratic
  exact ⟨sub_le_sub_left ((mul_le_of_le_one_right (sq_nonneg x) hs2).trans hx2) _,
    sub_le_self _ (mul_nonneg (sq_nonneg x) (sq_nonneg σ))⟩

private theorem i12HSBadKPower_norm_local (a : ℂ) {x σ T : ℝ} (hT : T < 1)
    (hx : |x| ≤ T) (hs : σ ∈ Ioo (0 : ℝ) 1) :
    ‖i12HSBadKPower a x σ‖ ≤ 1 + (1 - T ^ 2) ^ a.re := by
  have hT₀ := (abs_nonneg x).trans hx
  have hT₁ : 0 < 1 - T ^ 2 := by nlinarith
  obtain ⟨hg, hg₁⟩ := i12HSBadKQuadratic_lower hx hs
  rw [i12HSBadKPower, norm_cpow_eq_rpow_re_of_pos (hT₁.trans_le hg)]
  by_cases hn : 0 ≤ a.re
  · exact (Real.rpow_le_one (hT₁.trans_le hg).le hg₁ hn).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hT₁.le _))
  · exact (Real.rpow_le_rpow_of_nonpos hT₁ hg (le_of_not_ge hn)).trans
      (le_add_of_nonneg_left zero_le_one)

/-- The angular-power moment is absolutely convergent at every interior scale. -/
theorem integrableOn_i12HSBadKMomentN {b : ℂ} (hb : -1 < b.re) (a : ℂ) (n : ℕ)
    {x : ℝ} (hx : |x| < 1) :
    IntegrableOn (fun σ : ℝ => (σ : ℂ) ^ n * i12HSBadKWeight b σ *
      i12HSBadKPower a x σ) (Ioo 0 1) := by
  have hm : Measurable (fun σ : ℝ => (σ : ℂ) ^ n * i12HSBadKWeight b σ *
      i12HSBadKPower a x σ) := by
    unfold i12HSBadKWeight i12HSBadKPower i12HSBadKUnit i12HSBadKQuadratic
    fun_prop
  refine ((integrableOn_i12HSBadKWeight hb).norm.mul_const
    (1 + (1 - |x| ^ 2) ^ a.re)).mono' hm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun σ hs => ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hs.1.le]
  have hP : σ ^ n ≤ 1 := pow_le_one₀ hs.1.le hs.2.le
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hP)
    (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left
      (i12HSBadKPower_norm_local a hx le_rfl hs) (norm_nonneg _))

/-- Differentiation adds two powers of the angular variable and lowers the quadratic power. -/
theorem hasDerivAt_i12HSBadKMomentN {b : ℂ} (hb : -1 < b.re) (a : ℂ) (n : ℕ)
    {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (i12HSBadKMomentN b a n)
      (-2 * a * (x : ℂ) * i12HSBadKMomentN b (a - 1) (n + 2) x) x := by
  obtain ⟨T, hxT, hT⟩ := exists_between hx
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let F : ℝ → ℝ → ℂ := fun y σ => (σ : ℂ) ^ n * i12HSBadKWeight b σ * i12HSBadKPower a y σ
  let D : ℝ → ℝ → ℂ := fun y σ => (-2 * a * (y : ℂ)) *
    ((σ : ℂ) ^ (n + 2) * i12HSBadKWeight b σ * i12HSBadKPower (a - 1) y σ)
  let s : Set ℝ := {y | |y| < T}
  let C := 2 * ‖a‖ * (1 + (1 - T ^ 2) ^ (a - 1).re)
  have hc : s ∈ 𝓝 x := (isOpen_lt continuous_abs continuous_const).mem_nhds hxT
  have hm (y : ℝ) : Measurable (F y) := by
    unfold F i12HSBadKWeight i12HSBadKPower i12HSBadKUnit i12HSBadKQuadratic
    fun_prop
  have hdm (y : ℝ) : Measurable (D y) := by
    unfold D i12HSBadKWeight i12HSBadKPower i12HSBadKUnit i12HSBadKQuadratic
    fun_prop
  have hC : Integrable (fun σ => ‖i12HSBadKWeight b σ‖ * C) μ :=
    (integrableOn_i12HSBadKWeight hb).norm.mul_const C
  have hbD : ∀ᵐ σ ∂μ, ∀ y ∈ s, ‖D y σ‖ ≤ ‖i12HSBadKWeight b σ‖ * C := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with σ hs y hy
    have hy' : |y| < T := hy
    have hP : σ ^ (n + 2) ≤ 1 := pow_le_one₀ hs.1.le hs.2.le
    have hY : |y| ≤ 1 := (hy'.trans hT).le
    have hs0 : 0 ≤ σ := hs.1.le
    have hDy := i12HSBadKPower_norm_local (a - 1) hT hy'.le hs
    dsimp only [D, C]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, norm_ofNat,
      norm_real, norm_pow, norm_real, Real.norm_of_nonneg hs.1.le, Real.norm_eq_abs]
    calc
      _ ≤ (2 * ‖a‖ * 1) * (1 * ‖i12HSBadKWeight b σ‖ *
          (1 + (1 - T ^ 2) ^ (a - 1).re)) := by gcongr
      _ = _ := by ring
  have hd : ∀ᵐ σ ∂μ, ∀ y ∈ s, HasDerivAt (fun z => F z σ) (D y σ) y := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with σ hs y hy
    have hy' : |y| < T := hy
    have hT₀ := (abs_nonneg y).trans hy'.le
    have hT₁ : 0 < 1 - T ^ 2 := by nlinarith
    have hg := hT₁.trans_le (i12HSBadKQuadratic_lower hy'.le hs).1
    have hq : HasDerivAt (fun z => i12HSBadKQuadratic z σ) (-(2 * y * σ ^ 2)) y := by
      unfold i12HSBadKQuadratic
      simpa using ((hasDerivAt_pow 2 y).mul_const (σ ^ 2)).const_sub 1
    have h := (i12HSBad_hasDerivAt_cpow_real hq hg a).const_mul
      ((σ : ℂ) ^ n * i12HSBadKWeight b σ)
    apply h.congr_deriv
    unfold D i12HSBadKPower
    push_cast
    rw [pow_add]
    ring
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hc
    (Eventually.of_forall fun y => (hm y).aestronglyMeasurable)
    (integrableOn_i12HSBadKMomentN hb a n hx)
    (hdm x).aestronglyMeasurable hbD hC hd).2
  change HasDerivAt (i12HSBadKMomentN b a n) (∫ σ, D x σ ∂μ) x at h
  unfold D at h
  rw [integral_const_mul] at h
  exact h

theorem hasDerivAt_i12HSBadKMoment {ε : ℂ} (h0 : 0 < ε.re) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (i12HSBadKMoment ε) (i12HSBadKMomentSlope ε x) x := by
  have h := hasDerivAt_i12HSBadKMomentN (b := 2 * ε - 1) (by simp; linarith)
    (-3 * ε) 0 hx
  have he : i12HSBadKMomentN (2 * ε - 1) (-3 * ε) 0 = i12HSBadKMoment ε := by
    funext y
    simp [i12HSBadKMomentN, i12HSBadKMoment]
  rw [he] at h
  simpa only [i12HSBadKMomentN, i12HSBadKMomentSlope, zero_add, ofReal_pow] using h

end QED.ThreeLoopD
