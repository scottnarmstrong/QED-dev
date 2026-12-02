/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlMovingBase

/-!
# Domination for differentiation in the moving parameter

On a compact parameter interval the moving poles and their velocities
give a uniform bound for the derivatives of the external kernels.
The fixed kernels have zero parameter derivative.
-/

public section

open Set Real

namespace QED.ThreeLoopD

private theorem i2P2Ul_ker_deriv_cont (a : I2UlLetter) {c d : ℝ} (hc : 0 < c) (hd : d < 1) :
    ContinuousOn (i2P2Ul_letterDeriv a) (Icc c d) := by
  have h₀ (x : ℝ) (hx : x ∈ Icc c d) : 1-x ≠ 0 :=
    (sub_pos.mpr (hx.2.trans_lt hd)).ne'
  have h₁ (x : ℝ) (hx : x ∈ Icc c d) : 1+x ≠ 0 := by linarith [hc,hx.1]
  have hA : ContinuousOn (fun x : ℝ => 1-x) (Icc c d) :=
    continuousOn_const.sub continuousOn_id
  have hB : ContinuousOn (fun x : ℝ => 1+x) (Icc c d) :=
    continuousOn_const.add continuousOn_id
  cases a
  case zero => exact continuousOn_const
  case one => exact continuousOn_const
  case left => exact continuousOn_const.div (hA.pow 2) (fun x hx => pow_ne_zero 2 (h₀ x hx))
  case mid =>
    exact (continuousOn_const.mul continuousOn_id).div ((hB.mul hA).pow 2)
      (fun x hx => pow_ne_zero 2 (mul_ne_zero (h₁ x hx) (h₀ x hx)))
  case right => exact continuousOn_const.div (hA.pow 2) (fun x hx => pow_ne_zero 2 (h₀ x hx))

theorem i2P2Ul_moveKerDeriv_uniform (a : I2UlLetter) {c d : ℝ} (hc : 0 < c) (hd : d < 1) :
    ∃ C ≥ 0, ∀ t ∈ Ioo c d, ∀ v ∈ Ioo (0:ℝ) 1, |i2P2Ul_moveKerDeriv a t v| ≤ C := by
  by_cases h0 : a = .zero
  · subst a
    refine ⟨0,le_rfl,fun _ _ _ _ => ?_⟩
    simp [i2P2Ul_moveKerDeriv,i2P2Ul_letterDeriv]
  by_cases h1 : a = .one
  · subst a
    refine ⟨0,le_rfl,fun _ _ _ _ => ?_⟩
    simp [i2P2Ul_moveKerDeriv,i2P2Ul_letterDeriv]
  have hdC : ContinuousOn (fun x => |i2P2Ul_letterDeriv a x|) (Icc c d) :=
    (i2P2Ul_ker_deriv_cont a hc hd).abs
  obtain ⟨A,hA⟩ := (isCompact_Icc.image_of_continuousOn hdC).bddAbove
  let K := 2/c^2
  have hK : 0 ≤ K := by positivity
  refine ⟨max 0 A*K^2,by positivity,fun t ht v hv => ?_⟩
  have hz : t ∈ Ioo (0:ℝ) 1 := ⟨hc.trans ht.1,ht.2.trans hd⟩
  have hV := i2P2Ul_moveKer_ext_bound h0 h1 hz ⟨hv.1.le,hv.2.le⟩
  have hvK : |i2P2Ul_moveKer a t v| ≤ K := by
    refine hV.trans ((div_le_div_of_nonneg_right
      (show 2*(1-t) ≤ 2 by linarith [hz.1]) (sq_nonneg t)).trans ?_)
    exact div_le_div_of_nonneg_left two_pos.le (sq_pos_of_pos hc)
      (pow_le_pow_left₀ hc.le ht.1.le 2)
  have he : |i2P2Ul_letterDeriv a t| ≤ max 0 A :=
    (hA ⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩).trans (le_max_right _ _)
  rw [i2P2Ul_moveKerDeriv,abs_mul,abs_pow]
  exact mul_le_mul he (pow_le_pow_left₀ (abs_nonneg _) hvK 2) (by positivity) (le_max_left _ _)

theorem continuousOn_i2P2Ul_moveKerDeriv (a : I2UlLetter) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ContinuousOn (i2P2Ul_moveKerDeriv a t) (Ioo 0 1) := by
  unfold i2P2Ul_moveKerDeriv
  exact continuousOn_const.mul ((continuousOn_i2P2Ul_moveKer a ht).pow 2)

private theorem i2P2Ul_moveP_le_two_deriv {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_moveP v ≤ 2*i2P2Ul_moveP' v := by
  unfold i2P2Ul_moveP'
  rw [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)]
  have he : 1 ≤ 1/(1-v) := (one_le_div (sub_pos.mpr hv.2)).2 (by linarith [hv.1])
  exact le_mul_of_one_le_right (i2P2Ul_moveP_pos hv).le
    (he.trans (le_add_of_nonneg_left (one_div_nonneg.mpr hv.1.le)))

private theorem i2P2Ul_moveG_deriv_step_bound (a : I2UlLetter) (w : List I2UlLetter)
    {c d : ℝ} (hc : 0 < c) (hd : d < 1) :
    ∃ C ≥ 0, ∀ t ∈ Ioo c d, ∀ v ∈ Ioo (0:ℝ) 1,
      |i2P2Ul_moveKerDeriv a t v*i2P2Ul_moveG w t v| ≤ C*i2P2Ul_moveP' v := by
  obtain ⟨K,hK,hk⟩ := i2P2Ul_moveKerDeriv_uniform a hc hd
  cases hZ : i2P2Ul_moveZero w
  case true =>
    obtain ⟨D,hD,hg⟩ := i2P2Ul_moveG_zeroWord_bound w hZ
    refine ⟨2*(K*D),by positivity,fun t ht v hv => ?_⟩
    have h₁ : 1 ≤ 1/(1-v) := (one_le_div (sub_pos.mpr hv.2)).2 (by linarith [hv.1])
    have hv' : 1/sqrt v ≤ 2*i2P2Ul_moveP' v :=
      (le_mul_of_one_le_right (one_div_nonneg.mpr (sqrt_nonneg _)) h₁).trans
        (i2P2Ul_moveP'_dom hv)
    rw [abs_mul]
    calc
      _ ≤ K*(D*(1/sqrt v)) := mul_le_mul (hk t ht v hv) (hg t v hv) (abs_nonneg _) hK
      _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv' hD) hK).trans_eq
        (by ring)
  case false =>
    obtain ⟨D,hD,hg⟩ := i2P2Ul_moveG_bound hc hZ
    refine ⟨2*(K*D),by positivity,fun t ht v hv => ?_⟩
    rw [abs_mul]
    calc
      _ ≤ K*(D*i2P2Ul_moveP v) := mul_le_mul (hk t ht v hv)
        (hg t ⟨ht.1,ht.2.trans hd⟩ v hv) (abs_nonneg _) hK
      _ ≤ _ := (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (i2P2Ul_moveP_le_two_deriv hv) hD) hK).trans_eq (by ring)

theorem i2P2Ul_move_deriv_step_bound (a : I2UlLetter) (w : List I2UlLetter) {c d D : ℝ}
    (hc : 0 < c) (hd : d < 1) (hD : 0 ≤ D) {T : ℝ → ℝ → ℝ}
    (hT : ∀ t ∈ Ioo c d, ∀ v ∈ Ioo (0:ℝ) 1, |T t v| ≤ D*i2P2Ul_moveP v) :
    ∃ C ≥ 0, ∀ t ∈ Ioo c d, ∀ v ∈ Ioo (0:ℝ) 1,
      |i2P2Ul_moveKerDeriv a t v*i2P2Ul_moveG w t v+i2P2Ul_moveKer a t v*T t v| ≤
        C*i2P2Ul_moveP' v := by
  obtain ⟨A,hA,ha⟩ := i2P2Ul_moveG_deriv_step_bound a w hc hd
  let K := 1+2/c^2
  have hK : 0 ≤ K := by positivity
  refine ⟨A+2*(K*D),by positivity,fun t ht v hv => ?_⟩
  have hm := (i2P2Ul_moveKer_uniform hc (show t ∈ Ioo c 1 from ⟨ht.1,ht.2.trans hd⟩) hv a).1
  have h : |i2P2Ul_moveKer a t v*T t v| ≤ (2*(K*D))*i2P2Ul_moveP' v := by
    rw [abs_mul]
    calc
      _ ≤ K*(1/v+1/(1-v))*(D*i2P2Ul_moveP v) := by
        exact mul_le_mul hm (hT t ht v hv) (abs_nonneg _)
          (mul_nonneg hK (add_nonneg (one_div_nonneg.mpr hv.1.le)
            (one_div_nonneg.mpr (sub_nonneg.mpr hv.2.le))))
      _ = _ := by unfold i2P2Ul_moveP'; ring
  exact (abs_add_le ..).trans ((add_le_add (ha t ht v hv) h).trans_eq (by ring))

end QED.ThreeLoopD
