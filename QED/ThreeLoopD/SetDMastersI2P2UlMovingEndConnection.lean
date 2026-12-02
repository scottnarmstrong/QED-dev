/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlMovingEnd

/-!
# Adjacent-letter differentiation at the angular endpoint

Take the left angular limit in the deletion formula. A deletion
exposing a leading one has a vanishing coefficient, which controls
its endpoint growth.
-/

public section

open Set Real Filter Topology

namespace QED.ThreeLoopD

private theorem i2P2Ul_move_head_one_nonzero {w : List I2UlLetter}
    (hw : w.headD .zero = .one) : i2P2Ul_moveZero w = false := by
  cases w with
  | nil => cases hw
  | cons a w =>
    have h : a = .one := hw
    simp [i2P2Ul_moveZero,h]

private theorem tendsto_i2P2Ul_one_sub_moveG {w : List I2UlLetter} (hw : w.headD .zero = .one)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun v => (1-v)*i2P2Ul_moveG w t v) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨C,_,hb⟩ := i2P2Ul_moveG_bound (half_pos ht.1) (i2P2Ul_move_head_one_nonzero hw)
  have he := tendsto_i2P2Ul_one_sub_moveP_one.const_mul C
  rw [mul_zero] at he
  refine squeeze_zero_norm' ?_ he
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with v hv
  have hv1 := sub_pos.mpr hv.2
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hv1,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hb t ⟨half_lt_self ht.1,ht.2⟩ v hv) hv1.le

private theorem continuousAt_i2P2Ul_pairCoeff_one {a : I2UlLetter} (ha : a ≠ .one)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ContinuousAt (fun v => i2P2Ul_pairCoeff (v,0) (i2P2Ul_movePair t a)) 1 := by
  have he : i2P2Ul_letter a t ≠ 1 := i2P2Ul_letter_ne ha ht
  unfold i2P2Ul_pairCoeff i2P2Ul_movePair
  exact continuousAt_const.div (continuousAt_id.sub continuousAt_const)
    (sub_ne_zero.mpr he.symm)

private theorem tendsto_i2P2Ul_first_delete_one {a : I2UlLetter} (ha : a ≠ .one)
    (w : List I2UlLetter) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    let A := i2P2Ul_movePair t a
    let B := i2P2Ul_movePair t (w.headD .zero)
    Tendsto (fun v => (i2P2Ul_pairCoeff (v,0) A-i2P2Ul_pairCoeff A B)*i2P2Ul_moveG w t v)
      (𝓝[<] 1) (𝓝 ((i2P2Ul_pairCoeff (1,0) A-i2P2Ul_pairCoeff A B)*i2P2Ul_moveG w t 1)) := by
  let A := i2P2Ul_movePair t a
  let B := i2P2Ul_movePair t (w.headD .zero)
  change Tendsto (fun v => (i2P2Ul_pairCoeff (v,0) A-i2P2Ul_pairCoeff A B)*
    i2P2Ul_moveG w t v) (𝓝[<] 1)
      (𝓝 ((i2P2Ul_pairCoeff (1,0) A-i2P2Ul_pairCoeff A B)*i2P2Ul_moveG w t 1))
  by_cases hw : w.headD .zero = .one
  · have hB : B = (1,0) := by unfold B; rw [hw]; rfl
    have hA : 1-A.1 ≠ 0 := sub_ne_zero.mpr (i2P2Ul_letter_ne ha ht).symm
    let f (v : ℝ) := -A.2/((1-A.1)*(v-A.1))
    have hc : ContinuousAt f 1 :=
      continuousAt_const.div (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))
        (mul_ne_zero hA hA)
    have h := (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1:ℝ)))).mul
      (tendsto_i2P2Ul_one_sub_moveG hw ht)
    rw [mul_zero] at h
    rw [hB, i2P2Ul_pairCoeff_comm A (1,0),sub_self,zero_mul]
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with v hv
    have hvA : v-A.1 ≠ 0 := i2P2Ul_moveKer_ne ht hv
    unfold f i2P2Ul_pairCoeff
    dsimp only
    field_simp [hA,hvA]
    ring
  · have hc := (continuousAt_i2P2Ul_pairCoeff_one ha ht).sub
      (continuousAt_const (y := i2P2Ul_pairCoeff A B))
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
    simpa only [Pi.sub_apply] using h.mul (tendsto_i2P2Ul_moveG_upper_one w hw ht)

private theorem tendsto_i2P2Ul_comb_one {cs : List (ℝ × List I2UlLetter)} {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1)
    (hcs : ∀ c ∈ cs, c.2.headD .zero ≠ .one) :
    Tendsto (fun v => i2P2Ul_moveComb cs t v) (𝓝[<] 1) (𝓝 (i2P2Ul_moveComb cs t 1)) := by
  induction cs with
  | nil => exact tendsto_const_nhds
  | cons c cs ih =>
    have rest := ih (fun d hd => hcs d (List.mem_cons_of_mem _ hd))
    have h := (tendsto_i2P2Ul_moveG_upper_one c.2 (hcs c List.mem_cons_self) ht).const_mul c.1
    simpa only [i2P2Ul_moveComb_cons] using h.add rest

private theorem tendsto_i2P2Ul_drop_one (w : List I2UlLetter) (hw : w.headD .zero ≠ .one)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun v => i2P2Ul_moveComb (i2P2Ul_dropCoeffs t (v,0) w) t v) (𝓝[<] 1)
      (𝓝 (i2P2Ul_moveComb (i2P2Ul_dropCoeffs t (1,0) w) t 1)) := by
  cases w with
  | nil => exact tendsto_const_nhds
  | cons a w =>
    let A := i2P2Ul_movePair t a
    let cs := (i2P2Ul_dropCoeffs t A w).map (fun c => (c.1,a::c.2))
    have ha : a ≠ .one := hw
    have h : ∀ c ∈ cs, c.2.headD .zero ≠ .one := by
      intro c hc
      rcases List.mem_map.1 hc with ⟨e,he,rfl⟩
      exact ha
    exact (tendsto_i2P2Ul_first_delete_one ha w ht).add (tendsto_i2P2Ul_comb_one ht h)

private theorem i2P2Ul_moveT_eq_drop_one (w : List I2UlLetter) (hw : w.headD .zero ≠ .one)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_moveT w t 1 = i2P2Ul_moveComb (i2P2Ul_dropCoeffs t (1,0) w) t 1 := by
  have h := tendsto_i2P2Ul_drop_one w hw ht
  apply tendsto_nhds_unique (tendsto_i2P2Ul_moveT_upper_one w hw ht)
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with v hv
  exact (i2P2Ul_moveT_eq_drop w ht hv).symm

/-- Adjacent-letter formula for the parameter derivative at angular endpoint one. -/
theorem hasDerivAt_i2P2Ul_moveG_end (w : List I2UlLetter) (hw : w.headD .zero ≠ .one)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun s => i2P2Ul_moveG w s 1)
      (i2P2Ul_moveComb (i2P2Ul_dropCoeffs t (1,0) w) t 1) t :=
  (hasDerivAt_i2P2Ul_moveG_param_one w hw ht).congr_deriv (i2P2Ul_moveT_eq_drop_one w hw ht)

end QED.ThreeLoopD
