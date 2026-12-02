/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlMovingAdjacent
import QED.Polylog.ParamHPL

/-!
# The adjacent-letter formula in the open interval

The deletion formula and the differentiated recursion have the same
angular derivative and the same zero limit at the lower endpoint.
A deletion leaving a purely zero word has a vanishing coefficient
that controls its logarithmic growth.
-/

public section

open Set Real Filter Topology

namespace QED.ThreeLoopD

theorem tendsto_i2P2Ul_moveG_zero {w : List I2UlLetter}
    (hw : i2P2Ul_moveZero w = false) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    Tendsto (i2P2Ul_moveG w t) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,_,hb⟩ := i2P2Ul_moveG_bound (half_pos ht.1) hw
  have he := tendsto_i2P2Ul_moveP_zero.const_mul C
  rw [mul_zero] at he
  refine squeeze_zero_norm' ?_ he
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with v hv
  rw [Real.norm_eq_abs]
  exact hb t ⟨half_lt_self ht.1,ht.2⟩ v hv

private theorem tendsto_i2P2Ul_moveT_zero (w : List I2UlLetter) {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) :
    Tendsto (i2P2Ul_moveT w t) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,_,hb⟩ := i2P2Ul_moveT_bound (half_pos ht.1)
    (show (1+t)/2 < 1 by linarith [ht.2]) w
  have he := tendsto_i2P2Ul_moveP_zero.const_mul C
  rw [mul_zero] at he
  refine squeeze_zero_norm' ?_ he
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with v hv
  rw [Real.norm_eq_abs]
  exact hb t ⟨half_lt_self ht.1,by linarith [ht.2]⟩ v hv

private theorem tendsto_i2P2Ul_mul_zeroWord {w : List I2UlLetter}
    (hw : i2P2Ul_moveZero w = true) (t : ℝ) :
    Tendsto (fun v => v*i2P2Ul_moveG w t v) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,_,hb⟩ := i2P2Ul_moveG_zeroWord_bound w hw
  have h := (continuous_sqrt.continuousAt (x := (0:ℝ))).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  rw [sqrt_zero] at h
  have h' := h.const_mul C
  rw [mul_zero] at h'
  refine squeeze_zero_norm' ?_ h'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with v hv
  have hs := sqrt_pos.2 hv.1
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hv.1]
  refine (mul_le_mul_of_nonneg_left (hb t v hv) hv.1.le).trans_eq ?_
  have e : v*(1/sqrt v) = sqrt v := by
    rw [mul_one_div, div_eq_iff hs.ne', ← pow_two, sq_sqrt hv.1.le]
  rw [mul_left_comm,e]

private theorem continuousAt_i2P2Ul_pairCoeff_zero {a : I2UlLetter} {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) :
    ContinuousAt (fun v => i2P2Ul_pairCoeff (v,0) (i2P2Ul_movePair t a)) 0 := by
  by_cases ha : a = .zero
  · subst a
    have e : (fun v => i2P2Ul_pairCoeff (v,0) (i2P2Ul_movePair t .zero)) = fun _ => 0 := by
      funext v
      simp [i2P2Ul_pairCoeff,i2P2Ul_movePair,i2P2Ul_letter,i2P2Ul_letterDeriv]
    rw [e]
    exact continuousAt_const
  have hn := i2P2Ul_letter_ne ha ht
  change i2P2Ul_letter a t ≠ 0 at hn
  unfold i2P2Ul_pairCoeff i2P2Ul_movePair
  exact continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hn.symm)

private theorem tendsto_i2P2Ul_first_delete_zero (a : I2UlLetter) (w : List I2UlLetter)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    let A := i2P2Ul_movePair t a
    let B := i2P2Ul_movePair t (w.headD .zero)
    Tendsto (fun v => (i2P2Ul_pairCoeff (v,0) A-i2P2Ul_pairCoeff A B)*
      i2P2Ul_moveG w t v) (𝓝[>] 0) (𝓝 0) := by
  let A := i2P2Ul_movePair t a
  let B := i2P2Ul_movePair t (w.headD .zero)
  change Tendsto (fun v => (i2P2Ul_pairCoeff (v,0) A-i2P2Ul_pairCoeff A B)*
    i2P2Ul_moveG w t v) (𝓝[>] 0) (𝓝 0)
  cases hZ : i2P2Ul_moveZero w
  case false =>
    have h := (continuousAt_i2P2Ul_pairCoeff_zero (a := a) ht).sub
      (continuousAt_const (y := i2P2Ul_pairCoeff A B))
    have h' := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    simpa only [Pi.sub_apply,mul_zero] using h'.mul (tendsto_i2P2Ul_moveG_zero hZ ht)
  case true =>
    have hHead : w.headD .zero = .zero := by
      cases w with
      | nil => rfl
      | cons b w => exact (show b = .zero ∧ i2P2Ul_moveZero w = true by
          simpa [i2P2Ul_moveZero,Bool.and_eq_true] using hZ).1
    have hB : B = (0,0) := by dsimp only [B]; rw [hHead]; rfl
    by_cases hA : a = .zero
    · subst a
      rw [hB]
      simp [A,i2P2Ul_pairCoeff,i2P2Ul_movePair,i2P2Ul_letter,i2P2Ul_letterDeriv]
    have hA0 : A.1 ≠ 0 := i2P2Ul_letter_ne hA ht
    let b (v : ℝ) := -A.2/(A.1*(v-A.1))
    have hc : ContinuousAt b 0 :=
      continuousAt_const.div (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))
        (mul_ne_zero hA0 (sub_ne_zero.mpr hA0.symm))
    have h := (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).mul
      (tendsto_i2P2Ul_mul_zeroWord hZ t)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with v hv
    have hnv : v-A.1 ≠ 0 := i2P2Ul_moveKer_ne ht hv
    rw [hB]
    unfold b i2P2Ul_pairCoeff
    dsimp only
    field_simp [hA0,hnv]
    ring

private theorem tendsto_i2P2Ul_comb_zero {cs : List (ℝ × List I2UlLetter)} {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1)
    (hcs : ∀ c ∈ cs, i2P2Ul_moveZero c.2 = true → c.1 = 0) :
    Tendsto (i2P2Ul_moveComb cs t) (𝓝[>] 0) (𝓝 0) := by
  induction cs with
  | nil => exact tendsto_const_nhds
  | cons c cs ih =>
    have rest := ih (fun d hd => hcs d (List.mem_cons_of_mem _ hd))
    have h : Tendsto (fun v => c.1*i2P2Ul_moveG c.2 t v) (𝓝[>] 0) (𝓝 0) := by
      cases he : i2P2Ul_moveZero c.2
      case false =>
        simpa only [mul_zero] using (tendsto_i2P2Ul_moveG_zero he ht).const_mul c.1
      case true =>
        rw [hcs c List.mem_cons_self he]
        simpa only [zero_mul] using
          (tendsto_const_nhds (x := (0:ℝ)) : Tendsto (fun _ : ℝ => (0:ℝ)) (𝓝[>] 0) (𝓝 0))
    change Tendsto (fun v => i2P2Ul_moveComb (c::cs) t v) (𝓝[>] 0) (𝓝 0)
    simpa only [i2P2Ul_moveComb_cons,zero_add] using h.add rest

private theorem tendsto_i2P2Ul_drop_zero (w : List I2UlLetter) {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun v => i2P2Ul_moveComb (i2P2Ul_dropCoeffs t (v,0) w) t v)
      (𝓝[>] 0) (𝓝 0) := by
  cases w with
  | nil => exact tendsto_const_nhds
  | cons a w =>
    let A := i2P2Ul_movePair t a
    let B := i2P2Ul_movePair t (w.headD .zero)
    let cs := (i2P2Ul_dropCoeffs t A w).map (fun c => (c.1,a::c.2))
    have hz : ∀ c ∈ cs, i2P2Ul_moveZero c.2 = true → c.1 = 0 := by
      intro c hc hZ
      rcases List.mem_map.1 hc with ⟨e,he,rfl⟩
      have hh : a = .zero ∧ i2P2Ul_moveZero e.2 = true := by
        simpa [i2P2Ul_moveZero,Bool.and_eq_true] using hZ
      obtain ⟨rfl,h⟩ := hh
      exact i2P2Ul_drop_zero_coeff t w e he h
    have e := (tendsto_i2P2Ul_first_delete_zero a w ht).add (tendsto_i2P2Ul_comb_zero ht hz)
    change Tendsto (fun v => (i2P2Ul_pairCoeff (v,0) A-i2P2Ul_pairCoeff A B)*
      i2P2Ul_moveG w t v+i2P2Ul_moveComb cs t v) (𝓝[>] 0) (𝓝 0)
    simpa only [zero_add] using e

/-- The parameter derivative is the adjacent-letter deletion sum. -/
theorem i2P2Ul_moveT_eq_drop (w : List I2UlLetter) {t v : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_moveT w t v = i2P2Ul_moveComb (i2P2Ul_dropCoeffs t (v,0) w) t v := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih =>
    exact QED.Polylog.ParamHPL.eqOn_of_hasDerivAt_of_tendsto_left zero_lt_one
      (fun _ hz => hasDerivAt_i2P2Ul_moveT_upper a w ht hz)
      (fun _ hz => hasDerivAt_i2P2Ul_drop_upper a w ht hz (ih hz).symm)
      (tendsto_i2P2Ul_moveT_zero (a::w) ht) (tendsto_i2P2Ul_drop_zero (a::w) ht) hv

end QED.ThreeLoopD
