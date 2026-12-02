/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlMovingWords5
public import QED.Polylog.ParamHPL
public import QED.Polylog.Basic
import QED.ThreeLoopD.SetDMastersI2P2UlMovingSingleton
import QED.ThreeLoopD.SetDMastersI2P2UlMovingOrdinaryAux
import QED.ThreeLoopD.SetDMastersI2P2UlMovingOrdinaryNorm
import QED.ThreeLoopD.SetDMastersI2P2UlEndpointAux
import QED.Polylog.HPLRegular
import QED.Polylog.HPLValues3
import QED.Polylog.HPLValues
import QED.Polylog.HPLLowWeight

/-!
# Reduction of lower angular words to ordinary HPLs

Evaluate the adjacent-letter differential with the shorter word values.
The zero limit as the poles recede fixes each primitive.
-/

public section

open Set Real Filter Topology QED.Polylog
open QED.Polylog.HPL QED.Polylog.ParamHPL
open QED.Polylog.HPL.Letter

namespace QED.ThreeLoopD

open I2UlLetter (left mid right)

/-- Ordinary HPL expression for the angular word `aac`. -/
@[expose] noncomputable def i2P2Ul_lowWord_aac (t : ℝ) : ℝ :=
  hplSum (((-1*zeta3), []) :: (prepend zero [] ++
    prepend one [] ++ prepend negOne [((π^2/6), []), (1, [zero, zero]), (2, [negOne, zero])])) t

private theorem hasDerivAt_i2P2Ul_lowWord_aac {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt i2P2Ul_lowWord_aac
      (i2P2Ul_moveComb (i2P2Ul_dropCoeffs t (1,0) [left, left, right]) t 1) t := by
  have hh :=
    hasDerivAt_hplSum_letters ((-1*zeta3)) [] [] [((π^2/6), []), (1, [zero, zero]), (2, [negOne,
    zero])] ht
  refine hh.congr_deriv ?_
  rw [← i2P2Ul_movePair_one t]
  dsimp only [i2P2Ul_dropCoeffs, List.headD, List.map, i2P2Ul_moveComb]
  norm_num [i2P2Ul_pairCoeff_eq _ _ ht, i2P2Ul_moveCoeff,
    i2P2Ul_moveG_nil, hplSum_cons, hplSum_nil, hpl_nil, zero_mul, mul_zero,
    zero_add, add_zero, sub_self, mul_one]
  rw [i2P2Ul_move_word_aa ht, i2P2Ul_move_word_ac ht]
  norm_num [i2P2Ul_lowWord_aa, i2P2Ul_lowWord_ac, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  have hn := ht.1.ne'
  have hm := (sub_pos.mpr ht.2).ne'
  have hp : 1+t ≠ 0 := by linarith [ht.1]
  field_simp [hn,hm,hp]
  all_goals ring

private theorem tendsto_i2P2Ul_lowWord_aac : Tendsto i2P2Ul_lowWord_aac (𝓝[<] 1) (𝓝 0) := by
  have h0 :=
    (tendsto_hpl_of_head_ne_one (u := [zero, zero, negOne]) (by decide))
  have h1 :=
    tendsto_const_nhds (f := 𝓝[<] (1:ℝ)) (x := ((-1*zeta3) : ℝ))
  have h2 :=
    ((tendsto_hpl_of_head_ne_one (u := [zero, negOne, negOne]) (by decide))).const_mul (-2)
  have h3 :=
    ((tendsto_hpl_of_head_ne_one (u := [negOne, zero, negOne]) (by decide))).const_mul (-2)
  have h4 :=
    ((tendsto_hpl_of_head_ne_one (u := [negOne]) (by decide))).const_mul ((π^2/6))
  have h5 :=
    (((tendsto_log_one.pow 2)).mul (tendsto_hpl_of_head_ne_one (u := [negOne]) (by
    decide))).const_mul (1/2)
  have h6 :=
    ((tendsto_log_one).mul (tendsto_hpl_of_head_ne_one (u := [zero, negOne]) (by
    decide))).const_mul (-1)
  have h7 :=
    ((tendsto_log_one).mul (tendsto_hpl_of_head_ne_one (u := [negOne, negOne]) (by
    decide))).const_mul (2)
  have h :=
    (((((((h0).add h1).add h2).add h3).add h4).add h5).add h6).add h7
  have hz : (hpl [zero, zero, negOne] 1) + (-1*zeta3) + (-2*(hpl [zero, negOne, negOne] 1)) +
  (-2*(hpl [negOne, zero, negOne] 1)) + ((π^2/6)*(hpl [negOne] 1)) + (1/2*(0^2*(hpl [negOne] 1)))
  + (-1*(0*(hpl [zero, negOne] 1))) + (2*(0*(hpl [negOne, negOne] 1))) = (0:ℝ) := by
    rw [hpl_zero_zero_negOne_at_one, hpl_zero_negOne_at_one, hpl_zero_negOne_negOne_at_one,
    hpl_negOne_at_one, hpl_negOne_zero_negOne_at_one, hpl_negOne_negOne_at_one]
    ring
  rw [hz] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  norm_num [i2P2Ul_lowWord_aac, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  rw [i2P2Ul_low_norm_mm0 ht, i2P2Ul_low_norm_m00 ht]
  all_goals ring

theorem i2P2Ul_move_word_aac {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_moveG [left, left, right] t 1 = i2P2Ul_lowWord_aac t :=
  i2P2Ul_moveG_eq_of_derivative (by decide) (by decide)
    (fun s hs => hasDerivAt_i2P2Ul_lowWord_aac hs) tendsto_i2P2Ul_lowWord_aac ht

/-- Ordinary HPL expression for the angular word `ab0`. -/
@[expose] noncomputable def i2P2Ul_lowWord_ab0 (t : ℝ) : ℝ :=
  hplSum ((0, []) :: (prepend zero [(11, [zero, zero]), (3, [one, zero]), (-6, [negOne, zero])] ++
    prepend one [((-1*(π^2/6)), []), (3, [zero, zero]), (-2, [negOne, zero])] ++ prepend negOne
    [(-7, [zero, zero]), (-2, [one, zero]), (4, [negOne, zero])])) t

private theorem hasDerivAt_i2P2Ul_lowWord_ab0 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt i2P2Ul_lowWord_ab0
      (i2P2Ul_moveComb (i2P2Ul_dropCoeffs t (1,0) [left, mid, I2UlLetter.zero]) t 1) t := by
  have hh :=
    hasDerivAt_hplSum_letters (0) [(11, [zero, zero]), (3, [one, zero]), (-6, [negOne, zero])]
    [((-1*(π^2/6)), []), (3, [zero, zero]), (-2, [negOne, zero])] [(-7, [zero, zero]), (-2, [one,
    zero]), (4, [negOne, zero])] ht
  refine hh.congr_deriv ?_
  rw [← i2P2Ul_movePair_one t]
  dsimp only [i2P2Ul_dropCoeffs, List.headD, List.map, i2P2Ul_moveComb]
  norm_num [i2P2Ul_pairCoeff_eq _ _ ht, i2P2Ul_moveCoeff,
    i2P2Ul_moveG_nil, hplSum_cons, hplSum_nil, hpl_nil, zero_mul, mul_zero,
    zero_add, add_zero, sub_self, mul_one]
  rw [i2P2Ul_move_word_a0 ht, i2P2Ul_move_word_ab ht, i2P2Ul_move_word_b0 ht]
  norm_num [i2P2Ul_lowWord_a0, i2P2Ul_lowWord_ab, i2P2Ul_lowWord_b0, hplSum_cons, hplSum_nil,
  hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  have hn := ht.1.ne'
  have hm := (sub_pos.mpr ht.2).ne'
  have hp : 1+t ≠ 0 := by linarith [ht.1]
  field_simp [hn,hm,hp]
  all_goals ring

private theorem tendsto_i2P2Ul_lowWord_ab0 : Tendsto i2P2Ul_lowWord_ab0 (𝓝[<] 1) (𝓝 0) := by
  have h0 :=
    tendsto_i2P2Ul_H1_H0m_remainder
  have h1 :=
    ((tendsto_hpl_of_head_ne_one (u := [zero, negOne, negOne]) (by decide))).const_mul (-4)
  have h2 :=
    ((tendsto_hpl_of_head_ne_one (u := [negOne, zero, negOne]) (by decide))).const_mul (-4)
  have h3 :=
    ((tendsto_hpl_of_head_ne_one (u := [zero, zero, one]) (by decide))).const_mul (-3)
  have h4 :=
    ((tendsto_hpl_of_head_ne_one (u := [negOne, zero, one]) (by decide))).const_mul (2)
  have h5 :=
    ((tendsto_hpl_of_head_ne_one (u := [zero, zero, negOne]) (by decide))).const_mul (5)
  have h6 :=
    ((tendsto_log_one.pow 3)).const_mul (11/6)
  have h7 :=
    (tendsto_log_one).mul (tendsto_hpl_of_head_ne_one (u := [zero, negOne]) (by decide))
  have h8 :=
    ((tendsto_log_one).mul (tendsto_hpl_of_head_ne_one (u := [negOne, negOne]) (by
    decide))).const_mul (4)
  have h9 :=
    (((tendsto_log_one.pow 2)).mul (tendsto_hpl_of_head_ne_one (u := [negOne]) (by
    decide))).const_mul (-7/2)
  have h10 :=
    (((tendsto_i2P2Ul_H1_pow_mul_log 1)).mul tendsto_log_one).const_mul (3/2)
  have h11 :=
    (((tendsto_i2P2Ul_H1_pow_mul_log 1)).mul (tendsto_hpl_of_head_ne_one (u := [negOne]) (by
    decide))).const_mul (-2)
  have h :=
    (((((((((((h0).add h1).add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9).add
    h10).add h11
  have hz : 0 + (-4*(hpl [zero, negOne, negOne] 1)) + (-4*(hpl [negOne, zero, negOne] 1)) +
  (-3*(hpl [zero, zero, one] 1)) + (2*(hpl [negOne, zero, one] 1)) + (5*(hpl [zero, zero, negOne]
  1)) + (11/6*0^3) + (0*(hpl [zero, negOne] 1)) + (4*(0*(hpl [negOne, negOne] 1))) +
  (-7/2*(0^2*(hpl [negOne] 1))) + (3/2*(0*0)) + (-2*(0*(hpl [negOne] 1))) = (0:ℝ) := by
    rw [hpl_zero_zero_one_at_one, hpl_zero_zero_negOne_at_one, hpl_zero_negOne_at_one,
    hpl_zero_negOne_negOne_at_one, hpl_negOne_at_one, hpl_negOne_zero_one_at_one,
    hpl_negOne_zero_negOne_at_one, hpl_negOne_negOne_at_one]
    ring
  rw [hz] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  norm_num [i2P2Ul_lowWord_ab0, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  rw [hpl_zero_zero_zero t, i2P2Ul_low_norm_100 ht, i2P2Ul_low_norm_m00 ht, i2P2Ul_low_norm_010
  ht, i2P2Ul_low_norm_m10 ht, i2P2Ul_low_norm_0m0 ht, i2P2Ul_low_norm_1m0 ht, i2P2Ul_low_norm_mm0
  ht]
  all_goals ring

theorem i2P2Ul_move_word_ab0 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_moveG [left, mid, I2UlLetter.zero] t 1 = i2P2Ul_lowWord_ab0 t :=
  i2P2Ul_moveG_eq_of_derivative (by decide) (by decide)
    (fun s hs => hasDerivAt_i2P2Ul_lowWord_ab0 hs) tendsto_i2P2Ul_lowWord_ab0 ht

/-- Ordinary HPL expression for the angular word `ab1`. -/
@[expose] noncomputable def i2P2Ul_lowWord_ab1 (t : ℝ) : ℝ :=
  hplSum (((-1*zeta3), []) :: (prepend zero [(1, [one, zero]), (-2, [negOne, zero])] ++
    prepend one [((-1*(π^2/6)), []), (3, [zero, zero]), (-2, [negOne, zero])] ++ prepend negOne
    [(-3, [zero, zero]), (-2, [one, zero]), (4, [negOne, zero])])) t

private theorem hasDerivAt_i2P2Ul_lowWord_ab1 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt i2P2Ul_lowWord_ab1
      (i2P2Ul_moveComb (i2P2Ul_dropCoeffs t (1,0) [left, mid, I2UlLetter.one]) t 1) t := by
  have hh :=
    hasDerivAt_hplSum_letters ((-1*zeta3)) [(1, [one, zero]), (-2, [negOne, zero])]
    [((-1*(π^2/6)), []), (3, [zero, zero]), (-2, [negOne, zero])] [(-3, [zero, zero]), (-2, [one,
    zero]), (4, [negOne, zero])] ht
  refine hh.congr_deriv ?_
  rw [← i2P2Ul_movePair_one t]
  dsimp only [i2P2Ul_dropCoeffs, List.headD, List.map, i2P2Ul_moveComb]
  norm_num [i2P2Ul_pairCoeff_eq _ _ ht, i2P2Ul_moveCoeff,
    i2P2Ul_moveG_nil, hplSum_cons, hplSum_nil, hpl_nil, zero_mul, mul_zero,
    zero_add, add_zero, sub_self, mul_one]
  rw [i2P2Ul_move_word_a1 ht, i2P2Ul_move_word_ab ht, i2P2Ul_move_word_b1 ht]
  norm_num [i2P2Ul_lowWord_a1, i2P2Ul_lowWord_ab, i2P2Ul_lowWord_b1, hplSum_cons, hplSum_nil,
  hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  have hn := ht.1.ne'
  have hm := (sub_pos.mpr ht.2).ne'
  have hp : 1+t ≠ 0 := by linarith [ht.1]
  field_simp [hn,hm,hp]
  all_goals ring

private theorem tendsto_i2P2Ul_lowWord_ab1 : Tendsto i2P2Ul_lowWord_ab1 (𝓝[<] 1) (𝓝 0) := by
  have h0 :=
    (tendsto_hpl_of_head_ne_one (u := [zero, zero, one]) (by decide))
  have h1 :=
    (tendsto_hpl_of_head_ne_one (u := [zero, zero, negOne]) (by decide))
  have h2 :=
    tendsto_i2P2Ul_H1_H0m_remainder
  have h3 :=
    tendsto_const_nhds (f := 𝓝[<] (1:ℝ)) (x := ((-1*zeta3) : ℝ))
  have h4 :=
    ((tendsto_hpl_of_head_ne_one (u := [zero, negOne, negOne]) (by decide))).const_mul (-4)
  have h5 :=
    ((tendsto_hpl_of_head_ne_one (u := [negOne, zero, negOne]) (by decide))).const_mul (-4)
  have h6 :=
    ((tendsto_hpl_of_head_ne_one (u := [negOne, zero, one]) (by decide))).const_mul (2)
  have h7 :=
    (tendsto_log_one).mul (tendsto_hpl_of_head_ne_one (u := [zero, negOne]) (by decide))
  have h8 :=
    ((tendsto_log_one).mul (tendsto_hpl_of_head_ne_one (u := [zero, one]) (by decide))).const_mul
    (-2)
  have h9 :=
    ((tendsto_log_one).mul (tendsto_hpl_of_head_ne_one (u := [negOne, negOne]) (by
    decide))).const_mul (4)
  have h10 :=
    (((tendsto_log_one.pow 2)).mul (tendsto_hpl_of_head_ne_one (u := [negOne]) (by
    decide))).const_mul (-3/2)
  have h11 :=
    (((tendsto_i2P2Ul_H1_pow_mul_log 1)).mul tendsto_log_one).const_mul (3/2)
  have h12 :=
    (((tendsto_i2P2Ul_H1_pow_mul_log 1)).mul (tendsto_hpl_of_head_ne_one (u := [negOne]) (by
    decide))).const_mul (-2)
  have h :=
    ((((((((((((h0).add h1).add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9).add
    h10).add h11).add h12
  have hz : (hpl [zero, zero, one] 1) + (hpl [zero, zero, negOne] 1) + 0 + (-1*zeta3) + (-4*(hpl
  [zero, negOne, negOne] 1)) + (-4*(hpl [negOne, zero, negOne] 1)) + (2*(hpl [negOne, zero, one]
  1)) + (0*(hpl [zero, negOne] 1)) + (-2*(0*(hpl [zero, one] 1))) + (4*(0*(hpl [negOne, negOne]
  1))) + (-3/2*(0^2*(hpl [negOne] 1))) + (3/2*(0*0)) + (-2*(0*(hpl [negOne] 1))) = (0:ℝ) := by
    rw [hpl_zero_zero_one_at_one, hpl_zero_zero_negOne_at_one, hpl_zero_one_at_one,
    hpl_zero_negOne_at_one, hpl_zero_negOne_negOne_at_one, hpl_negOne_at_one,
    hpl_negOne_zero_one_at_one, hpl_negOne_zero_negOne_at_one, hpl_negOne_negOne_at_one]
    ring
  rw [hz] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  norm_num [i2P2Ul_lowWord_ab1, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  rw [i2P2Ul_low_norm_010 ht, i2P2Ul_low_norm_m10 ht, i2P2Ul_low_norm_0m0 ht, i2P2Ul_low_norm_1m0
  ht, i2P2Ul_low_norm_mm0 ht, i2P2Ul_low_norm_100 ht, i2P2Ul_low_norm_m00 ht]
  all_goals ring

theorem i2P2Ul_move_word_ab1 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_moveG [left, mid, I2UlLetter.one] t 1 = i2P2Ul_lowWord_ab1 t :=
  i2P2Ul_moveG_eq_of_derivative (by decide) (by decide)
    (fun s hs => hasDerivAt_i2P2Ul_lowWord_ab1 hs) tendsto_i2P2Ul_lowWord_ab1 ht

/-- Ordinary HPL expression for the angular word `aba`. -/
@[expose] noncomputable def i2P2Ul_lowWord_aba (t : ℝ) : ℝ :=
  hplSum (((-2*zeta3), []) :: (prepend zero [((-1*(π^2/6)), []), (-1, [zero, zero]), (-2, [negOne,
  zero])] ++
    prepend one [] ++ prepend negOne [((2*(π^2/6)), []), (-2, [zero, zero]), (4, [negOne,
    zero])])) t

private theorem hasDerivAt_i2P2Ul_lowWord_aba {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt i2P2Ul_lowWord_aba
      (i2P2Ul_moveComb (i2P2Ul_dropCoeffs t (1,0) [left, mid, left]) t 1) t := by
  have hh :=
    hasDerivAt_hplSum_letters ((-2*zeta3)) [((-1*(π^2/6)), []), (-1, [zero, zero]), (-2, [negOne,
    zero])] [] [((2*(π^2/6)), []), (-2, [zero, zero]), (4, [negOne, zero])] ht
  refine hh.congr_deriv ?_
  rw [← i2P2Ul_movePair_one t]
  dsimp only [i2P2Ul_dropCoeffs, List.headD, List.map, i2P2Ul_moveComb]
  norm_num [i2P2Ul_pairCoeff_eq _ _ ht, i2P2Ul_moveCoeff,
    i2P2Ul_moveG_nil, hplSum_cons, hplSum_nil, hpl_nil, zero_mul, mul_zero,
    zero_add, add_zero, sub_self, mul_one]
  rw [i2P2Ul_move_word_ab ht, i2P2Ul_move_word_ba ht]
  norm_num [i2P2Ul_lowWord_ab, i2P2Ul_lowWord_ba, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  have hn := ht.1.ne'
  have hm := (sub_pos.mpr ht.2).ne'
  have hp : 1+t ≠ 0 := by linarith [ht.1]
  field_simp [hn,hm,hp]
  all_goals ring

private theorem tendsto_i2P2Ul_lowWord_aba : Tendsto i2P2Ul_lowWord_aba (𝓝[<] 1) (𝓝 0) := by
  have h0 :=
    ((tendsto_hpl_of_head_ne_one (u := [zero, negOne, negOne]) (by decide))).const_mul (-4)
  have h1 :=
    ((tendsto_hpl_of_head_ne_one (u := [negOne, zero, negOne]) (by decide))).const_mul (-4)
  have h2 :=
    tendsto_const_nhds (f := 𝓝[<] (1:ℝ)) (x := ((-2*zeta3) : ℝ))
  have h3 :=
    ((tendsto_hpl_of_head_ne_one (u := [zero, zero, negOne]) (by decide))).const_mul (2)
  have h4 :=
    ((tendsto_log_one.pow 3)).const_mul (-1/6)
  have h5 :=
    (((tendsto_log_one.pow 2)).mul (tendsto_hpl_of_head_ne_one (u := [negOne]) (by
    decide))).const_mul (-1)
  have h6 :=
    (tendsto_log_one).const_mul ((-1*(π^2/6)))
  have h7 :=
    ((tendsto_hpl_of_head_ne_one (u := [negOne]) (by decide))).const_mul ((2*(π^2/6)))
  have h8 :=
    ((tendsto_log_one).mul (tendsto_hpl_of_head_ne_one (u := [negOne, negOne]) (by
    decide))).const_mul (4)
  have h :=
    ((((((((h0).add h1).add h2).add h3).add h4).add h5).add h6).add h7).add h8
  have hz : (-4*(hpl [zero, negOne, negOne] 1)) + (-4*(hpl [negOne, zero, negOne] 1)) + (-2*zeta3)
  + (2*(hpl [zero, zero, negOne] 1)) + (-1/6*0^3) + (-1*(0^2*(hpl [negOne] 1))) + ((-1*(π^2/6))*0)
  + ((2*(π^2/6))*(hpl [negOne] 1)) + (4*(0*(hpl [negOne, negOne] 1))) = (0:ℝ) := by
    rw [hpl_zero_zero_negOne_at_one, hpl_zero_negOne_negOne_at_one, hpl_negOne_at_one,
    hpl_negOne_zero_negOne_at_one, hpl_negOne_negOne_at_one]
    ring
  rw [hz] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  norm_num [i2P2Ul_lowWord_aba, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  rw [hpl_zero_zero_zero t, i2P2Ul_low_norm_m00 ht, i2P2Ul_low_norm_0m0 ht, i2P2Ul_low_norm_mm0
  ht, hpl_zero t]
  all_goals ring

theorem i2P2Ul_move_word_aba {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_moveG [left, mid, left] t 1 = i2P2Ul_lowWord_aba t :=
  i2P2Ul_moveG_eq_of_derivative (by decide) (by decide)
    (fun s hs => hasDerivAt_i2P2Ul_lowWord_aba hs) tendsto_i2P2Ul_lowWord_aba ht

/-- Ordinary HPL expression for the angular word `abb`. -/
@[expose] noncomputable def i2P2Ul_lowWord_abb (t : ℝ) : ℝ :=
  hplSum ((0, []) :: (prepend zero [((π^2/6), []), (-7, [zero, zero]), (2, [negOne, zero])] ++
    prepend one [] ++ prepend negOne [(4, [zero, zero])])) t

private theorem hasDerivAt_i2P2Ul_lowWord_abb {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt i2P2Ul_lowWord_abb
      (i2P2Ul_moveComb (i2P2Ul_dropCoeffs t (1,0) [left, mid, mid]) t 1) t := by
  have hh :=
    hasDerivAt_hplSum_letters (0) [((π^2/6), []), (-7, [zero, zero]), (2, [negOne, zero])] [] [(4,
    [zero, zero])] ht
  refine hh.congr_deriv ?_
  rw [← i2P2Ul_movePair_one t]
  dsimp only [i2P2Ul_dropCoeffs, List.headD, List.map, i2P2Ul_moveComb]
  norm_num [i2P2Ul_pairCoeff_eq _ _ ht, i2P2Ul_moveCoeff,
    i2P2Ul_moveG_nil, hplSum_cons, hplSum_nil, hpl_nil, zero_mul, mul_zero,
    zero_add, add_zero, sub_self, mul_one]
  rw [i2P2Ul_move_word_ab ht, i2P2Ul_move_word_bb ht]
  norm_num [i2P2Ul_lowWord_ab, i2P2Ul_lowWord_bb, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  have hn := ht.1.ne'
  have hm := (sub_pos.mpr ht.2).ne'
  have hp : 1+t ≠ 0 := by linarith [ht.1]
  field_simp [hn,hm,hp]
  all_goals ring

private theorem tendsto_i2P2Ul_lowWord_abb : Tendsto i2P2Ul_lowWord_abb (𝓝[<] 1) (𝓝 0) := by
  have h0 :=
    ((tendsto_log_one.pow 3)).const_mul (-7/6)
  have h1 :=
    (tendsto_log_one).const_mul ((π^2/6))
  have h2 :=
    ((tendsto_log_one).mul (tendsto_hpl_of_head_ne_one (u := [zero, negOne]) (by
    decide))).const_mul (-2)
  have h3 :=
    (((tendsto_log_one.pow 2)).mul (tendsto_hpl_of_head_ne_one (u := [negOne]) (by
    decide))).const_mul (2)
  have h :=
    (((h0).add h1).add h2).add h3
  have hz : (-7/6*0^3) + ((π^2/6)*0) + (-2*(0*(hpl [zero, negOne] 1))) + (2*(0^2*(hpl [negOne]
  1))) = (0:ℝ) := by
    rw [hpl_zero_negOne_at_one, hpl_negOne_at_one]
    ring
  rw [hz] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  norm_num [i2P2Ul_lowWord_abb, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  rw [hpl_zero_zero_zero t, i2P2Ul_low_norm_m00 ht, i2P2Ul_low_norm_0m0 ht, hpl_zero t]
  all_goals ring

theorem i2P2Ul_move_word_abb {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_moveG [left, mid, mid] t 1 = i2P2Ul_lowWord_abb t :=
  i2P2Ul_moveG_eq_of_derivative (by decide) (by decide)
    (fun s hs => hasDerivAt_i2P2Ul_lowWord_abb hs) tendsto_i2P2Ul_lowWord_abb ht

/-- Ordinary HPL expression for the angular word `ac0`. -/
@[expose] noncomputable def i2P2Ul_lowWord_ac0 (t : ℝ) : ℝ :=
  hplSum (((2*zeta3), []) :: (prepend zero [] ++
    prepend one [((-1*(π^2/6)), []), (-2, [negOne, zero])] ++ prepend negOne [((-2*(π^2/6)), []),
    (-1, [zero, zero]), (-2, [one, zero])])) t

private theorem hasDerivAt_i2P2Ul_lowWord_ac0 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt i2P2Ul_lowWord_ac0
      (i2P2Ul_moveComb (i2P2Ul_dropCoeffs t (1,0) [left, right, I2UlLetter.zero]) t 1) t := by
  have hh :=
    hasDerivAt_hplSum_letters ((2*zeta3)) [] [((-1*(π^2/6)), []), (-2, [negOne, zero])]
    [((-2*(π^2/6)), []), (-1, [zero, zero]), (-2, [one, zero])] ht
  refine hh.congr_deriv ?_
  rw [← i2P2Ul_movePair_one t]
  dsimp only [i2P2Ul_dropCoeffs, List.headD, List.map, i2P2Ul_moveComb]
  norm_num [i2P2Ul_pairCoeff_eq _ _ ht, i2P2Ul_moveCoeff,
    i2P2Ul_moveG_nil, hplSum_cons, hplSum_nil, hpl_nil, zero_mul, mul_zero,
    zero_add, add_zero, sub_self, mul_one]
  rw [i2P2Ul_move_word_a0 ht, i2P2Ul_move_word_ac ht, i2P2Ul_move_word_c0 ht]
  norm_num [i2P2Ul_lowWord_a0, i2P2Ul_lowWord_ac, i2P2Ul_lowWord_c0, hplSum_cons, hplSum_nil,
  hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  have hn := ht.1.ne'
  have hm := (sub_pos.mpr ht.2).ne'
  have hp : 1+t ≠ 0 := by linarith [ht.1]
  field_simp [hn,hm,hp]
  all_goals ring

private theorem tendsto_i2P2Ul_lowWord_ac0 : Tendsto i2P2Ul_lowWord_ac0 (𝓝[<] 1) (𝓝 0) := by
  have h0 :=
    tendsto_i2P2Ul_H1_H0m_remainder
  have h1 :=
    ((tendsto_hpl_of_head_ne_one (u := [zero, zero, negOne]) (by decide))).const_mul (-1)
  have h2 :=
    ((tendsto_hpl_of_head_ne_one (u := [negOne, zero, one]) (by decide))).const_mul (2)
  have h3 :=
    tendsto_const_nhds (f := 𝓝[<] (1:ℝ)) (x := ((2*zeta3) : ℝ))
  have h4 :=
    (tendsto_log_one).mul (tendsto_hpl_of_head_ne_one (u := [zero, negOne]) (by decide))
  have h5 :=
    ((tendsto_hpl_of_head_ne_one (u := [negOne]) (by decide))).const_mul ((-2*(π^2/6)))
  have h6 :=
    (((tendsto_log_one.pow 2)).mul (tendsto_hpl_of_head_ne_one (u := [negOne]) (by
    decide))).const_mul (-1/2)
  have h7 :=
    (((tendsto_i2P2Ul_H1_pow_mul_log 1)).mul (tendsto_hpl_of_head_ne_one (u := [negOne]) (by
    decide))).const_mul (-2)
  have h :=
    (((((((h0).add h1).add h2).add h3).add h4).add h5).add h6).add h7
  have hz : 0 + (-1*(hpl [zero, zero, negOne] 1)) + (2*(hpl [negOne, zero, one] 1)) + (2*zeta3) +
  (0*(hpl [zero, negOne] 1)) + ((-2*(π^2/6))*(hpl [negOne] 1)) + (-1/2*(0^2*(hpl [negOne] 1))) +
  (-2*(0*(hpl [negOne] 1))) = (0:ℝ) := by
    rw [hpl_zero_zero_negOne_at_one, hpl_zero_negOne_at_one, hpl_negOne_at_one,
    hpl_negOne_zero_one_at_one]
    ring
  rw [hz] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  norm_num [i2P2Ul_lowWord_ac0, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  rw [i2P2Ul_low_norm_m10 ht, i2P2Ul_low_norm_m00 ht, i2P2Ul_low_norm_1m0 ht]
  all_goals ring

theorem i2P2Ul_move_word_ac0 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_moveG [left, right, I2UlLetter.zero] t 1 = i2P2Ul_lowWord_ac0 t :=
  i2P2Ul_moveG_eq_of_derivative (by decide) (by decide)
    (fun s hs => hasDerivAt_i2P2Ul_lowWord_ac0 hs) tendsto_i2P2Ul_lowWord_ac0 ht

/-- Ordinary HPL expression for the angular word `ac1`. -/
@[expose] noncomputable def i2P2Ul_lowWord_ac1 (t : ℝ) : ℝ :=
  hplSum ((zeta3, []) :: (prepend zero [(1, [one, zero]), (-2, [negOne, zero])] ++
    prepend one [((-1*(π^2/6)), []), (-2, [negOne, zero])] ++ prepend negOne [((-2*(π^2/6)), []),
    (-1, [zero, zero]), (-2, [one, zero])])) t

private theorem hasDerivAt_i2P2Ul_lowWord_ac1 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt i2P2Ul_lowWord_ac1
      (i2P2Ul_moveComb (i2P2Ul_dropCoeffs t (1,0) [left, right, I2UlLetter.one]) t 1) t := by
  have hh :=
    hasDerivAt_hplSum_letters (zeta3) [(1, [one, zero]), (-2, [negOne, zero])] [((-1*(π^2/6)),
    []), (-2, [negOne, zero])] [((-2*(π^2/6)), []), (-1, [zero, zero]), (-2, [one, zero])] ht
  refine hh.congr_deriv ?_
  rw [← i2P2Ul_movePair_one t]
  dsimp only [i2P2Ul_dropCoeffs, List.headD, List.map, i2P2Ul_moveComb]
  norm_num [i2P2Ul_pairCoeff_eq _ _ ht, i2P2Ul_moveCoeff,
    i2P2Ul_moveG_nil, hplSum_cons, hplSum_nil, hpl_nil, zero_mul, mul_zero,
    zero_add, add_zero, sub_self, mul_one]
  rw [i2P2Ul_move_word_a1 ht, i2P2Ul_move_word_ac ht, i2P2Ul_move_word_c1 ht]
  norm_num [i2P2Ul_lowWord_a1, i2P2Ul_lowWord_ac, i2P2Ul_lowWord_c1, hplSum_cons, hplSum_nil,
  hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  have hn := ht.1.ne'
  have hm := (sub_pos.mpr ht.2).ne'
  have hp : 1+t ≠ 0 := by linarith [ht.1]
  field_simp [hn,hm,hp]
  all_goals ring

private theorem tendsto_i2P2Ul_lowWord_ac1 : Tendsto i2P2Ul_lowWord_ac1 (𝓝[<] 1) (𝓝 0) := by
  have h0 :=
    tendsto_i2P2Ul_H1_H0m_remainder
  have h1 :=
    tendsto_const_nhds (f := 𝓝[<] (1:ℝ)) (x := (zeta3 : ℝ))
  have h2 :=
    ((tendsto_hpl_of_head_ne_one (u := [zero, zero, one]) (by decide))).const_mul (-2)
  have h3 :=
    ((tendsto_hpl_of_head_ne_one (u := [negOne, zero, one]) (by decide))).const_mul (2)
  have h4 :=
    ((tendsto_hpl_of_head_ne_one (u := [zero, zero, negOne]) (by decide))).const_mul (3)
  have h5 :=
    (tendsto_log_one).mul (tendsto_hpl_of_head_ne_one (u := [zero, one]) (by decide))
  have h6 :=
    ((tendsto_log_one).mul (tendsto_hpl_of_head_ne_one (u := [zero, negOne]) (by
    decide))).const_mul (-1)
  have h7 :=
    ((tendsto_hpl_of_head_ne_one (u := [negOne]) (by decide))).const_mul ((-2*(π^2/6)))
  have h8 :=
    (((tendsto_log_one.pow 2)).mul (tendsto_hpl_of_head_ne_one (u := [negOne]) (by
    decide))).const_mul (-1/2)
  have h9 :=
    (((tendsto_i2P2Ul_H1_pow_mul_log 1)).mul (tendsto_hpl_of_head_ne_one (u := [negOne]) (by
    decide))).const_mul (-2)
  have h :=
    (((((((((h0).add h1).add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9
  have hz : 0 + zeta3 + (-2*(hpl [zero, zero, one] 1)) + (2*(hpl [negOne, zero, one] 1)) + (3*(hpl
  [zero, zero, negOne] 1)) + (0*(hpl [zero, one] 1)) + (-1*(0*(hpl [zero, negOne] 1))) +
  ((-2*(π^2/6))*(hpl [negOne] 1)) + (-1/2*(0^2*(hpl [negOne] 1))) + (-2*(0*(hpl [negOne] 1))) =
  (0:ℝ) := by
    rw [hpl_zero_zero_one_at_one, hpl_zero_zero_negOne_at_one, hpl_zero_one_at_one,
    hpl_zero_negOne_at_one, hpl_negOne_at_one, hpl_negOne_zero_one_at_one]
    ring
  rw [hz] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  norm_num [i2P2Ul_lowWord_ac1, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  rw [i2P2Ul_low_norm_m00 ht, i2P2Ul_low_norm_010 ht, i2P2Ul_low_norm_m10 ht, i2P2Ul_low_norm_0m0
  ht, i2P2Ul_low_norm_1m0 ht]
  all_goals ring

theorem i2P2Ul_move_word_ac1 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_moveG [left, right, I2UlLetter.one] t 1 = i2P2Ul_lowWord_ac1 t :=
  i2P2Ul_moveG_eq_of_derivative (by decide) (by decide)
    (fun s hs => hasDerivAt_i2P2Ul_lowWord_ac1 hs) tendsto_i2P2Ul_lowWord_ac1 ht

end QED.ThreeLoopD
