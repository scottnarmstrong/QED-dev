/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlMovingEndConnection
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Limit of the moving hyperlogarithms as the poles escape

Every external kernel contributes a common small parameter factor.
The recursive bounds preserve this factor even when a fixed kernel
precedes the moving letter.
-/

public section

open Set Real MeasureTheory Filter Topology

namespace QED.ThreeLoopD

/-- Recognition of words using only the two fixed letters. -/
@[expose] def i2P2Ul_moveFixed : List I2UlLetter → Bool
  | [] => true
  | a::w => (decide (a = .zero) || decide (a = .one)) && i2P2Ul_moveFixed w

private theorem i2P2Ul_moveFixed_of_zero (w : List I2UlLetter)
    (hw : i2P2Ul_moveZero w = true) : i2P2Ul_moveFixed w = true := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have h : a = .zero ∧ i2P2Ul_moveZero w = true := by
      simpa [i2P2Ul_moveZero,Bool.and_eq_true] using hw
    obtain ⟨rfl,h⟩ := h
    simpa [i2P2Ul_moveFixed] using ih h

private theorem i2P2Ul_moveZero_of_moving {w : List I2UlLetter}
    (hw : i2P2Ul_moveFixed w = false) : i2P2Ul_moveZero w = false := by
  cases hZ : i2P2Ul_moveZero w
  · rfl
  · exact Bool.noConfusion (hw.symm.trans (i2P2Ul_moveFixed_of_zero w hZ))

private noncomputable def i2P2Ul_moveE (t : ℝ) : ℝ := 2*(1-t)/t^2

private theorem i2P2Ul_moveE_nonneg {t : ℝ} (ht : t < 1) : 0 ≤ i2P2Ul_moveE t :=
  div_nonneg (mul_nonneg two_pos.le (sub_nonneg.mpr ht.le)) (sq_nonneg _)

private theorem i2P2Ul_move_free_le_deriv {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_moveP v ≤ 2*i2P2Ul_moveP' v ∧ 1/sqrt v ≤ 2*i2P2Ul_moveP' v := by
  have he : 1 ≤ 1/(1-v) := (one_le_div (sub_pos.mpr hv.2)).2 (by linarith [hv.1])
  constructor
  · unfold i2P2Ul_moveP'
    rw [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)]
    exact le_mul_of_one_le_right (i2P2Ul_moveP_pos hv).le
      (he.trans (le_add_of_nonneg_left (one_div_nonneg.mpr hv.1.le)))
  · exact (le_mul_of_one_le_right (one_div_nonneg.mpr (sqrt_nonneg _)) he).trans
      (i2P2Ul_moveP'_dom hv)

private theorem i2P2Ul_moveG_le_deriv {c : ℝ} (hc : 0 < c) (w : List I2UlLetter) :
    ∃ C ≥ 0, ∀ t ∈ Ioo c 1, ∀ v ∈ Ioo (0:ℝ) 1, |i2P2Ul_moveG w t v| ≤ C*i2P2Ul_moveP' v := by
  cases hZ : i2P2Ul_moveZero w
  case true =>
    obtain ⟨C,hC,h⟩ := i2P2Ul_moveG_zeroWord_bound w hZ
    refine ⟨2*C,by positivity,fun t ht v hv => (h t v hv).trans ?_⟩
    exact (mul_le_mul_of_nonneg_left (i2P2Ul_move_free_le_deriv hv).2 hC).trans_eq (by ring)
  case false =>
    obtain ⟨C,hC,h⟩ := i2P2Ul_moveG_bound hc hZ
    refine ⟨2*C,by positivity,fun t ht v hv => (h t ht v hv).trans ?_⟩
    exact (mul_le_mul_of_nonneg_left (i2P2Ul_move_free_le_deriv hv).1 hC).trans_eq (by ring)

private theorem i2P2Ul_move_integral_small {a : I2UlLetter} {w : List I2UlLetter} {t v C : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (hw : i2P2Ul_moveZero (a::w) = false)
    (hb : ∀ y ∈ Ioo (0:ℝ) 1,
      |i2P2Ul_moveKer a t y*i2P2Ul_moveG w t y| ≤ (C*i2P2Ul_moveE t)*i2P2Ul_moveP' y) :
    |i2P2Ul_moveG (a::w) t v| ≤ (C*i2P2Ul_moveE t)*i2P2Ul_moveP v := by
  have hi := integrableOn_i2P2Ul_moveG_step a w ht hv hw
  obtain ⟨hP,eP⟩ := integral_i2P2Ul_moveP' hv
  rw [i2P2Ul_moveG_cons_of_false hw, ← eP, ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans
    (setIntegral_mono_on hi.abs (hP.const_mul _) measurableSet_Ioo
      (fun y hy => hb y ⟨hy.1,hy.2.trans hv.2⟩))

private theorem i2P2Ul_moveG_small {c : ℝ} (hc : 0 < c) (w : List I2UlLetter)
    (hw : i2P2Ul_moveFixed w = false) :
    ∃ C ≥ 0, ∀ t ∈ Ioo c 1, ∀ v ∈ Ioo (0:ℝ) 1,
      |i2P2Ul_moveG w t v| ≤ (C*i2P2Ul_moveE t)*i2P2Ul_moveP v := by
  induction w with
  | nil => cases hw
  | cons a w ih =>
    have hz := i2P2Ul_moveZero_of_moving hw
    by_cases h : a = .zero ∨ a = .one
    · have h' : i2P2Ul_moveFixed w = false := by
        rcases h with rfl | rfl <;> simpa [i2P2Ul_moveFixed] using hw
      obtain ⟨D,hD,hb⟩ := ih h'
      let K := 1+2/c^2
      have hK : 0 ≤ K := by positivity
      refine ⟨2*K*D,by positivity,fun t ht v hv => ?_⟩
      have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨hc.trans ht.1,ht.2⟩
      apply i2P2Ul_move_integral_small ht' hv hz
      intro y hy
      rw [abs_mul]
      have hker := (i2P2Ul_moveKer_uniform hc ht hy a).1
      calc
        _ ≤ (K*(1/y+1/(1-y)))*((D*i2P2Ul_moveE t)*i2P2Ul_moveP y) :=
          mul_le_mul hker (hb t ht y hy) (abs_nonneg _)
            (mul_nonneg hK (add_nonneg (one_div_nonneg.mpr hy.1.le)
              (one_div_nonneg.mpr (sub_nonneg.mpr hy.2.le))))
        _ = _ := by unfold i2P2Ul_moveP'; ring
    obtain ⟨D,hD,hb⟩ := i2P2Ul_moveG_le_deriv hc w
    refine ⟨D,hD,fun t ht v hv => ?_⟩
    have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨hc.trans ht.1,ht.2⟩
    apply i2P2Ul_move_integral_small ht' hv hz
    intro y hy
    rw [abs_mul]
    have hker := i2P2Ul_moveKer_ext_bound (fun he => h (Or.inl he)) (fun he => h (Or.inr he))
      ht' ⟨hy.1.le,hy.2.le⟩
    change |i2P2Ul_moveKer a t y| ≤ i2P2Ul_moveE t at hker
    exact (mul_le_mul hker (hb t ht y hy) (abs_nonneg _) (i2P2Ul_moveE_nonneg ht.2)).trans_eq
      (by ring)

private theorem i2P2Ul_full_small {c : ℝ} (hc : 0 < c) {a : I2UlLetter} (ha : a ≠ .one)
    (w : List I2UlLetter) (hw : i2P2Ul_moveFixed (a::w) = false) :
    ∃ C ≥ 0, ∀ t ∈ Ioo c 1, |i2P2Ul_moveG (a::w) t 1| ≤
      (C*i2P2Ul_moveE t)*∫ v in Ioo (0:ℝ) 1, i2P2Ul_moveRootDom v := by
  have hz := i2P2Ul_moveZero_of_moving hw
  suffices hh : ∃ C ≥ 0, ∀ t ∈ Ioo c 1, ∀ y ∈ Ioo (0:ℝ) 1,
      |i2P2Ul_moveKer a t y*i2P2Ul_moveG w t y| ≤
        (C*i2P2Ul_moveE t)*i2P2Ul_moveRootDom y by
    obtain ⟨C,hC,hb⟩ := hh
    refine ⟨C,hC,fun t ht => ?_⟩
    have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨hc.trans ht.1,ht.2⟩
    have hi := (integrableOn_i2P2Ul_move_full ha w hz ht').1
    rw [i2P2Ul_moveG_cons_of_false hz, ← integral_const_mul]
    exact abs_integral_le_integral_abs.trans
      (setIntegral_mono_on hi.abs (integrableOn_i2P2Ul_moveRootDom.const_mul _) measurableSet_Ioo
        (hb t ht))
  by_cases ha' : a = .zero
  · subst a
    have hw' : i2P2Ul_moveFixed w = false := by simpa [i2P2Ul_moveFixed] using hw
    obtain ⟨D,hD,hb⟩ := i2P2Ul_moveG_small hc w hw'
    refine ⟨2*D,by positivity,fun t ht y hy => ?_⟩
    rw [abs_mul,i2P2Ul_moveKer_fixed.1,abs_of_pos (one_div_pos.mpr hy.1)]
    calc
      _ ≤ (1/y)*((D*i2P2Ul_moveE t)*i2P2Ul_moveP y) :=
        mul_le_mul_of_nonneg_left (hb t ht y hy) (one_div_nonneg.mpr hy.1.le)
      _ = (D*i2P2Ul_moveE t)*((1/y)*i2P2Ul_moveP y) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (i2P2Ul_moveP_div_le_rootDom hy)
        (mul_nonneg hD (i2P2Ul_moveE_nonneg ht.2))).trans_eq (by ring)
  obtain ⟨D,hD,hb⟩ := i2P2Ul_moveG_le_rootDom hc w
  refine ⟨D,hD,fun t ht y hy => ?_⟩
  have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨hc.trans ht.1,ht.2⟩
  rw [abs_mul]
  have hker : |i2P2Ul_moveKer a t y| ≤ i2P2Ul_moveE t :=
    i2P2Ul_moveKer_ext_bound ha' ha ht' ⟨hy.1.le,hy.2.le⟩
  exact (mul_le_mul hker (hb t ht y hy) (abs_nonneg _) (i2P2Ul_moveE_nonneg ht.2)).trans_eq
    (by ring)

/-- A convergent angular word containing a moving pole tends to zero as the poles recede. -/
theorem tendsto_i2P2Ul_moveG_param_one_of_moving (w : List I2UlLetter)
    (hhead : w.headD .zero ≠ .one) (hw : i2P2Ul_moveFixed w = false) :
    Tendsto (fun t => i2P2Ul_moveG w t 1) (𝓝[<] 1) (𝓝 0) := by
  cases w with
  | nil => cases hw
  | cons a w =>
    obtain ⟨C,_,hb⟩ := i2P2Ul_full_small (show (0:ℝ) < 1/2 by norm_num) hhead w hw
    have hc : ContinuousAt i2P2Ul_moveE 1 := by
      unfold i2P2Ul_moveE
      exact (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
        (continuousAt_id.pow 2) (by norm_num)
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
    have he : i2P2Ul_moveE 1 = 0 := by simp [i2P2Ul_moveE]
    rw [he] at h
    have hp := (h.const_mul C).mul_const (∫ v in Ioo (0:ℝ) 1, i2P2Ul_moveRootDom v)
    rw [mul_zero,zero_mul] at hp
    refine squeeze_zero_norm' ?_ hp
    filter_upwards [Ioo_mem_nhdsLT (show (1/2:ℝ) < 1 by norm_num)] with t ht
    rw [Real.norm_eq_abs]
    exact hb t ht

end QED.ThreeLoopD
