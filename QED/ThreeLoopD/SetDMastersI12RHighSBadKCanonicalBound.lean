/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadKCanonical

/-!
# Set (d), master I₁₂: uniform bounds for the scale system

On a compact scale interval the positive real beta weight normalizes
the angular moments. The second component has an explicit vanishing
scale factor, so its singular coefficient in the system is harmless.
-/

public section

open Set MeasureTheory Complex

namespace QED.ThreeLoopD

private theorem i12HSBadKBase_norm_eq (e : ℝ) :
    ‖i12HSBadKBase (e : ℂ)‖ =
      ∫ σ in Ioo (0 : ℝ) 1, ‖i12HSBadKWeight (2 * (e : ℂ) - 1) σ‖ := by
  let b := 2 * (e : ℂ) - 1
  let W : ℝ → ℂ := i12HSBadKWeight b
  have he : EqOn W (fun σ => (‖W σ‖ : ℂ)) (Ioo 0 1) := by
    intro σ hs
    have ht := i12HSBadKUnit_pos hs
    unfold W i12HSBadKWeight
    dsimp only
    rw [norm_cpow_eq_rpow_re_of_pos ht, ofReal_cpow ht.le]
    have hB : (b.re : ℂ) = b := by unfold b; simp
    rw [hB]
  change ‖∫ σ in Ioo (0 : ℝ) 1, W σ‖ = _
  rw [setIntegral_congr_fun measurableSet_Ioo he, integral_complex_ofReal, norm_real,
    Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]

private theorem norm_i12HSBadKNormalizedMoment_le {e T x : ℝ} (he : 0 < e)
    (hT : T < 1) (hx : |x| ≤ T) {a : ℂ} (ha : -2 ≤ a.re) (n : ℕ) :
    ‖i12HSBadKMomentN (2 * (e : ℂ) - 1) a n x / i12HSBadKBase (e : ℂ)‖ ≤
      (1 - T ^ 2) ^ (-2 : ℝ) := by
  let b := 2 * (e : ℂ) - 1
  let C := (1 - T ^ 2) ^ (-2 : ℝ)
  have hB := i12HSBadKBase_ne_zero (ε := (e : ℂ)) (by simpa using he)
  have hb : -1 < b.re := by unfold b; simp; linarith
  have hT₀ := (abs_nonneg x).trans hx
  have hm : 0 < 1 - T ^ 2 := by nlinarith
  have hC : 0 ≤ C := Real.rpow_nonneg hm.le _
  have h := (integrableOn_i12HSBadKWeight hb).norm.const_mul C
  have hI : ‖i12HSBadKMomentN b a n x‖ ≤
      ∫ σ in Ioo (0 : ℝ) 1, C * ‖i12HSBadKWeight b σ‖ := by
    unfold i12HSBadKMomentN
    refine norm_integral_le_of_norm_le h
      (ae_restrict_of_forall_mem measurableSet_Ioo fun σ hs => ?_)
    obtain ⟨hl, hh⟩ := i12HSBadKQuadratic_lower hx hs
    have hg := hm.trans_le hl
    have hi : ‖i12HSBadKPower a x σ‖ ≤ C := by
      unfold i12HSBadKPower C
      rw [norm_cpow_eq_rpow_re_of_pos hg]
      exact (Real.rpow_le_rpow_of_exponent_ge hg hh ha).trans
        (Real.rpow_le_rpow_of_nonpos hm hl (by norm_num))
    rw [norm_mul, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hs.1.le]
    have hP : σ ^ n ≤ 1 := pow_le_one₀ hs.1.le hs.2.le
    calc
      _ ≤ ‖i12HSBadKWeight b σ‖ * ‖i12HSBadKPower a x σ‖ :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hP) (norm_nonneg _)
      _ ≤ ‖i12HSBadKWeight b σ‖ * C := mul_le_mul_of_nonneg_left hi (norm_nonneg _)
      _ = _ := mul_comm _ _
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hB)]
  rw [integral_const_mul, ← i12HSBadKBase_norm_eq e] at hI
  exact hI

/-- Uniform compact-scale bounds for positive regulators and both normalized components. -/
theorem i12HSBadKCanonical_bound {e T x : ℝ} (he : 0 < e) (hε : e < 1 / 100)
    (hT : T < 1) (hx : |x| ≤ T) :
    ‖i12HSBadKF (e : ℂ) x‖ ≤ (1 - T ^ 2) ^ (-2 : ℝ) ∧
      ‖i12HSBadKRatio (e : ℂ) x‖ ≤ 12 * (1 - T ^ 2) ^ (-2 : ℝ) := by
  let C := (1 - T ^ 2) ^ (-2 : ℝ)
  have hF : ‖i12HSBadKF (e : ℂ) x‖ ≤ C := by
    have h := norm_i12HSBadKNormalizedMoment_le he hT hx
      (a := -3 * (e : ℂ)) (by simp; linarith) 0
    simpa [C, i12HSBadKF, i12HSBadKMomentN, i12HSBadKMoment] using h
  have hS := norm_i12HSBadKNormalizedMoment_le he hT hx
    (a := -3 * (e : ℂ) - 1) (by simp; linarith) 2
  have hX : |x| < 1 := hx.trans_lt hT
  have hq : 0 ≤ i12HSBadKUnit x := by unfold i12HSBadKUnit; nlinarith [abs_lt.mp hX]
  have hq' := i12HSBadKUnit_le_one x
  refine ⟨hF, ?_⟩
  unfold i12HSBadKRatio
  rw [mul_div_assoc]
  calc
    _ ≤ ‖(6 * (i12HSBadKUnit x : ℂ)) *
        (i12HSBadKMomentN (2 * (e : ℂ) - 1) (-3 * (e : ℂ) - 1) 2 x /
          i12HSBadKBase (e : ℂ))‖ + ‖6 * i12HSBadKF (e : ℂ) x‖ := norm_sub_le _ _
    _ ≤ 6 * C + 6 * C := by
      rw [norm_mul, norm_mul, norm_ofNat, norm_real, Real.norm_of_nonneg hq, norm_mul,
        norm_ofNat]
      gcongr
      linarith
    _ = _ := by unfold C; ring

end QED.ThreeLoopD
