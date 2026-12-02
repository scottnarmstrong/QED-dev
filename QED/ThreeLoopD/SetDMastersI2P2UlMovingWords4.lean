/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlMovingWords3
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

/-- Ordinary HPL expression for the angular word `a00`. -/
@[expose] noncomputable def i2P2Ul_lowWord_a00 (t : ℝ) : ℝ :=
  hplSum ((0, []) :: (prepend zero [((-1*(π^2/6)), []), (-1, [zero, zero]), (-1, [one, zero])] ++
    prepend one [((-1*(π^2/6)), []), (-1, [zero, zero]), (-1, [one, zero])] ++ prepend negOne []))
    t

private theorem hasDerivAt_i2P2Ul_lowWord_a00 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt i2P2Ul_lowWord_a00
      (i2P2Ul_moveComb (i2P2Ul_dropCoeffs t (1,0)
        [left, I2UlLetter.zero, I2UlLetter.zero]) t 1) t := by
  have hh :=
    hasDerivAt_hplSum_letters (0) [((-1*(π^2/6)), []), (-1, [zero, zero]), (-1, [one, zero])]
    [((-1*(π^2/6)), []), (-1, [zero, zero]), (-1, [one, zero])] [] ht
  refine hh.congr_deriv ?_
  rw [← i2P2Ul_movePair_one t]
  dsimp only [i2P2Ul_dropCoeffs, List.headD, List.map, i2P2Ul_moveComb]
  norm_num [i2P2Ul_pairCoeff_eq _ _ ht, i2P2Ul_moveCoeff,
    i2P2Ul_moveG_nil, hplSum_cons, hplSum_nil, hpl_nil, zero_mul, mul_zero,
    zero_add, add_zero, sub_self, mul_one]
  rw [i2P2Ul_moveG_00_end t, i2P2Ul_move_word_a0 ht]
  norm_num [i2P2Ul_lowWord_a0, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  have hn := ht.1.ne'
  have hm := (sub_pos.mpr ht.2).ne'
  have hp : 1+t ≠ 0 := by linarith [ht.1]
  field_simp [hn,hm,hp]
  all_goals ring

private theorem tendsto_i2P2Ul_lowWord_a00 : Tendsto i2P2Ul_lowWord_a00 (𝓝[<] 1) (𝓝 0) := by
  have h0 :=
    (tendsto_hpl_of_head_ne_one (u := [zero, zero, one]) (by decide))
  have h1 :=
    tendsto_i2P2Ul_H1_H01_remainder
  have h2 :=
    ((tendsto_hpl_of_head_ne_one (u := [zero, one, one]) (by decide))).const_mul (-1)
  have h3 :=
    ((tendsto_log_one.pow 3)).const_mul (-1/6)
  have h4 :=
    (tendsto_log_one).const_mul ((-1*(π^2/6)))
  have h5 :=
    ((tendsto_i2P2Ul_H1_pow_mul_log 2)).const_mul (-1/2)
  have h6 :=
    (((tendsto_i2P2Ul_H1_pow_mul_log 1)).mul tendsto_log_one).const_mul (-1/2)
  have h :=
    ((((((h0).add h1).add h2).add h3).add h4).add h5).add h6
  have hz : (hpl [zero, zero, one] 1) + 0 + (-1*(hpl [zero, one, one] 1)) + (-1/6*0^3) +
  ((-1*(π^2/6))*0) + (-1/2*0) + (-1/2*(0*0)) = (0:ℝ) := by
    rw [hpl_zero_zero_one_at_one, hpl_zero_one_one_at_one]
    ring
  rw [hz] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  norm_num [i2P2Ul_lowWord_a00, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  rw [hpl_zero_zero_zero t, i2P2Ul_low_norm_100 ht, i2P2Ul_low_norm_010 ht, i2P2Ul_low_norm_110
  ht, hpl_zero t]
  all_goals ring

theorem i2P2Ul_move_word_a00 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_moveG [left, I2UlLetter.zero, I2UlLetter.zero] t 1 = i2P2Ul_lowWord_a00 t :=
  i2P2Ul_moveG_eq_of_derivative (by decide) (by decide)
    (fun s hs => hasDerivAt_i2P2Ul_lowWord_a00 hs) tendsto_i2P2Ul_lowWord_a00 ht

/-- Ordinary HPL expression for the angular word `a01`. -/
@[expose] noncomputable def i2P2Ul_lowWord_a01 (t : ℝ) : ℝ :=
  hplSum (((-1*zeta3), []) :: (prepend zero [(-1, [one, zero])] ++
    prepend one [((-1*(π^2/6)), []), (-1, [one, zero])] ++ prepend negOne [])) t

private theorem hasDerivAt_i2P2Ul_lowWord_a01 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt i2P2Ul_lowWord_a01
      (i2P2Ul_moveComb (i2P2Ul_dropCoeffs t (1,0)
        [left, I2UlLetter.zero, I2UlLetter.one]) t 1) t := by
  have hh :=
    hasDerivAt_hplSum_letters ((-1*zeta3)) [(-1, [one, zero])] [((-1*(π^2/6)), []), (-1, [one,
    zero])] [] ht
  refine hh.congr_deriv ?_
  rw [← i2P2Ul_movePair_one t]
  dsimp only [i2P2Ul_dropCoeffs, List.headD, List.map, i2P2Ul_moveComb]
  norm_num [i2P2Ul_pairCoeff_eq _ _ ht, i2P2Ul_moveCoeff,
    i2P2Ul_moveG_nil, hplSum_cons, hplSum_nil, hpl_nil, zero_mul, mul_zero,
    zero_add, add_zero, sub_self, mul_one]
  rw [i2P2Ul_moveG_01_end ht, i2P2Ul_move_word_a1 ht]
  norm_num [i2P2Ul_lowWord_a1, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  have hn := ht.1.ne'
  have hm := (sub_pos.mpr ht.2).ne'
  have hp : 1+t ≠ 0 := by linarith [ht.1]
  field_simp [hn,hm,hp]
  all_goals ring

private theorem tendsto_i2P2Ul_lowWord_a01 : Tendsto i2P2Ul_lowWord_a01 (𝓝[<] 1) (𝓝 0) := by
  have h0 :=
    tendsto_i2P2Ul_H1_H01_remainder
  have h1 :=
    ((tendsto_hpl_of_head_ne_one (u := [zero, one, one]) (by decide))).const_mul (-1)
  have h2 :=
    tendsto_const_nhds (f := 𝓝[<] (1:ℝ)) (x := ((-1*zeta3) : ℝ))
  have h3 :=
    ((tendsto_hpl_of_head_ne_one (u := [zero, zero, one]) (by decide))).const_mul (2)
  have h4 :=
    ((tendsto_log_one).mul (tendsto_hpl_of_head_ne_one (u := [zero, one]) (by decide))).const_mul
    (-1)
  have h5 :=
    ((tendsto_i2P2Ul_H1_pow_mul_log 2)).const_mul (-1/2)
  have h :=
    (((((h0).add h1).add h2).add h3).add h4).add h5
  have hz : 0 + (-1*(hpl [zero, one, one] 1)) + (-1*zeta3) + (2*(hpl [zero, zero, one] 1)) +
  (-1*(0*(hpl [zero, one] 1))) + (-1/2*0) = (0:ℝ) := by
    rw [hpl_zero_zero_one_at_one, hpl_zero_one_at_one, hpl_zero_one_one_at_one]
    ring
  rw [hz] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  norm_num [i2P2Ul_lowWord_a01, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  rw [i2P2Ul_low_norm_010 ht, i2P2Ul_low_norm_110 ht]
  all_goals ring

theorem i2P2Ul_move_word_a01 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_moveG [left, I2UlLetter.zero, I2UlLetter.one] t 1 = i2P2Ul_lowWord_a01 t :=
  i2P2Ul_moveG_eq_of_derivative (by decide) (by decide)
    (fun s hs => hasDerivAt_i2P2Ul_lowWord_a01 hs) tendsto_i2P2Ul_lowWord_a01 ht

/-- Ordinary HPL expression for the angular word `a0a`. -/
@[expose] noncomputable def i2P2Ul_lowWord_a0a (t : ℝ) : ℝ :=
  hplSum (((-2*zeta3), []) :: (prepend zero [((-1*(π^2/6)), []), (-1, [zero, zero]), (-1, [one,
  zero])] ++
    prepend one [] ++ prepend negOne [])) t

private theorem hasDerivAt_i2P2Ul_lowWord_a0a {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt i2P2Ul_lowWord_a0a
      (i2P2Ul_moveComb (i2P2Ul_dropCoeffs t (1,0)
        [left, I2UlLetter.zero, left]) t 1) t := by
  have hh :=
    hasDerivAt_hplSum_letters ((-2*zeta3)) [((-1*(π^2/6)), []), (-1, [zero, zero]), (-1, [one,
    zero])] [] [] ht
  refine hh.congr_deriv ?_
  rw [← i2P2Ul_movePair_one t]
  dsimp only [i2P2Ul_dropCoeffs, List.headD, List.map, i2P2Ul_moveComb]
  norm_num [i2P2Ul_pairCoeff_eq _ _ ht, i2P2Ul_moveCoeff,
    i2P2Ul_moveG_nil, hplSum_cons, hplSum_nil, hpl_nil, zero_mul, mul_zero,
    zero_add, add_zero, sub_self, mul_one]
  rw [i2P2Ul_move_word_0a ht]
  norm_num [i2P2Ul_lowWord_0a, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  have hn := ht.1.ne'
  have hm := (sub_pos.mpr ht.2).ne'
  have hp : 1+t ≠ 0 := by linarith [ht.1]
  field_simp [hn,hm,hp]
  all_goals ring

private theorem tendsto_i2P2Ul_lowWord_a0a : Tendsto i2P2Ul_lowWord_a0a (𝓝[<] 1) (𝓝 0) := by
  have h0 :=
    tendsto_const_nhds (f := 𝓝[<] (1:ℝ)) (x := ((-2*zeta3) : ℝ))
  have h1 :=
    ((tendsto_hpl_of_head_ne_one (u := [zero, zero, one]) (by decide))).const_mul (2)
  have h2 :=
    ((tendsto_log_one.pow 3)).const_mul (-1/6)
  have h3 :=
    ((tendsto_log_one).mul (tendsto_hpl_of_head_ne_one (u := [zero, one]) (by decide))).const_mul
    (-1)
  have h4 :=
    (tendsto_log_one).const_mul ((-1*(π^2/6)))
  have h :=
    ((((h0).add h1).add h2).add h3).add h4
  have hz : (-2*zeta3) + (2*(hpl [zero, zero, one] 1)) + (-1/6*0^3) + (-1*(0*(hpl [zero, one] 1)))
  + ((-1*(π^2/6))*0) = (0:ℝ) := by
    rw [hpl_zero_zero_one_at_one, hpl_zero_one_at_one]
    ring
  rw [hz] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  norm_num [i2P2Ul_lowWord_a0a, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  rw [hpl_zero_zero_zero t, i2P2Ul_low_norm_010 ht, hpl_zero t]
  all_goals ring

theorem i2P2Ul_move_word_a0a {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_moveG [left, I2UlLetter.zero, left] t 1 = i2P2Ul_lowWord_a0a t :=
  i2P2Ul_moveG_eq_of_derivative (by decide) (by decide)
    (fun s hs => hasDerivAt_i2P2Ul_lowWord_a0a hs) tendsto_i2P2Ul_lowWord_a0a ht

/-- Ordinary HPL expression for the angular word `a0b`. -/
@[expose] noncomputable def i2P2Ul_lowWord_a0b (t : ℝ) : ℝ :=
  hplSum ((0, []) :: (prepend zero [(-7, [zero, zero]), (-2, [one, zero]), (4, [negOne, zero])] ++
    prepend one [] ++ prepend negOne [((-1*(π^2/6)), []), (3, [zero, zero]), (-2, [negOne,
    zero])])) t

private theorem hasDerivAt_i2P2Ul_lowWord_a0b {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt i2P2Ul_lowWord_a0b
      (i2P2Ul_moveComb (i2P2Ul_dropCoeffs t (1,0)
        [left, I2UlLetter.zero, mid]) t 1) t := by
  have hh :=
    hasDerivAt_hplSum_letters (0) [(-7, [zero, zero]), (-2, [one, zero]), (4, [negOne, zero])] []
    [((-1*(π^2/6)), []), (3, [zero, zero]), (-2, [negOne, zero])] ht
  refine hh.congr_deriv ?_
  rw [← i2P2Ul_movePair_one t]
  dsimp only [i2P2Ul_dropCoeffs, List.headD, List.map, i2P2Ul_moveComb]
  norm_num [i2P2Ul_pairCoeff_eq _ _ ht, i2P2Ul_moveCoeff,
    i2P2Ul_moveG_nil, hplSum_cons, hplSum_nil, hpl_nil, zero_mul, mul_zero,
    zero_add, add_zero, sub_self, mul_one]
  rw [i2P2Ul_move_word_0b ht, i2P2Ul_move_word_ab ht]
  norm_num [i2P2Ul_lowWord_0b, i2P2Ul_lowWord_ab, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  have hn := ht.1.ne'
  have hm := (sub_pos.mpr ht.2).ne'
  have hp : 1+t ≠ 0 := by linarith [ht.1]
  field_simp [hn,hm,hp]
  all_goals ring

private theorem tendsto_i2P2Ul_lowWord_a0b : Tendsto i2P2Ul_lowWord_a0b (𝓝[<] 1) (𝓝 0) := by
  have h0 :=
    ((tendsto_hpl_of_head_ne_one (u := [zero, zero, negOne]) (by decide))).const_mul (-5)
  have h1 :=
    ((tendsto_hpl_of_head_ne_one (u := [zero, negOne, negOne]) (by decide))).const_mul (2)
  have h2 :=
    ((tendsto_hpl_of_head_ne_one (u := [negOne, zero, negOne]) (by decide))).const_mul (2)
  have h3 :=
    ((tendsto_hpl_of_head_ne_one (u := [zero, zero, one]) (by decide))).const_mul (4)
  have h4 :=
    ((tendsto_log_one.pow 3)).const_mul (-7/6)
  have h5 :=
    (tendsto_log_one).mul (tendsto_hpl_of_head_ne_one (u := [zero, negOne]) (by decide))
  have h6 :=
    ((tendsto_hpl_of_head_ne_one (u := [negOne]) (by decide))).const_mul ((-1*(π^2/6)))
  have h7 :=
    ((tendsto_log_one).mul (tendsto_hpl_of_head_ne_one (u := [zero, one]) (by decide))).const_mul
    (-2)
  have h8 :=
    ((tendsto_log_one).mul (tendsto_hpl_of_head_ne_one (u := [negOne, negOne]) (by
    decide))).const_mul (-2)
  have h9 :=
    (((tendsto_log_one.pow 2)).mul (tendsto_hpl_of_head_ne_one (u := [negOne]) (by
    decide))).const_mul (3/2)
  have h :=
    (((((((((h0).add h1).add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9
  have hz : (-5*(hpl [zero, zero, negOne] 1)) + (2*(hpl [zero, negOne, negOne] 1)) + (2*(hpl
  [negOne, zero, negOne] 1)) + (4*(hpl [zero, zero, one] 1)) + (-7/6*0^3) + (0*(hpl [zero, negOne]
  1)) + ((-1*(π^2/6))*(hpl [negOne] 1)) + (-2*(0*(hpl [zero, one] 1))) + (-2*(0*(hpl [negOne,
  negOne] 1))) + (3/2*(0^2*(hpl [negOne] 1))) = (0:ℝ) := by
    rw [hpl_zero_zero_one_at_one, hpl_zero_zero_negOne_at_one, hpl_zero_one_at_one,
    hpl_zero_negOne_at_one, hpl_zero_negOne_negOne_at_one, hpl_negOne_at_one,
    hpl_negOne_zero_negOne_at_one, hpl_negOne_negOne_at_one]
    ring
  rw [hz] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  norm_num [i2P2Ul_lowWord_a0b, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  rw [hpl_zero_zero_zero t, i2P2Ul_low_norm_m00 ht, i2P2Ul_low_norm_010 ht, i2P2Ul_low_norm_0m0
  ht, i2P2Ul_low_norm_mm0 ht]
  all_goals ring

theorem i2P2Ul_move_word_a0b {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_moveG [left, I2UlLetter.zero, mid] t 1 = i2P2Ul_lowWord_a0b t :=
  i2P2Ul_moveG_eq_of_derivative (by decide) (by decide)
    (fun s hs => hasDerivAt_i2P2Ul_lowWord_a0b hs) tendsto_i2P2Ul_lowWord_a0b ht

/-- Ordinary HPL expression for the angular word `a0c`. -/
@[expose] noncomputable def i2P2Ul_lowWord_a0c (t : ℝ) : ℝ :=
  hplSum (((-1*zeta3), []) :: (prepend zero [(1, [one, zero]), (-2, [negOne, zero])] ++
    prepend one [] ++ prepend negOne [])) t

private theorem hasDerivAt_i2P2Ul_lowWord_a0c {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt i2P2Ul_lowWord_a0c
      (i2P2Ul_moveComb (i2P2Ul_dropCoeffs t (1,0)
        [left, I2UlLetter.zero, right]) t 1) t := by
  have hh :=
    hasDerivAt_hplSum_letters ((-1*zeta3)) [(1, [one, zero]), (-2, [negOne, zero])] [] [] ht
  refine hh.congr_deriv ?_
  rw [← i2P2Ul_movePair_one t]
  dsimp only [i2P2Ul_dropCoeffs, List.headD, List.map, i2P2Ul_moveComb]
  norm_num [i2P2Ul_pairCoeff_eq _ _ ht, i2P2Ul_moveCoeff,
    i2P2Ul_moveG_nil, hplSum_cons, hplSum_nil, hpl_nil, zero_mul, mul_zero,
    zero_add, add_zero, sub_self, mul_one]
  rw [i2P2Ul_move_word_0c ht, i2P2Ul_move_word_ac ht]
  norm_num [i2P2Ul_lowWord_0c, i2P2Ul_lowWord_ac, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  have hn := ht.1.ne'
  have hm := (sub_pos.mpr ht.2).ne'
  have hp : 1+t ≠ 0 := by linarith [ht.1]
  field_simp [hn,hm,hp]
  all_goals ring

private theorem tendsto_i2P2Ul_lowWord_a0c : Tendsto i2P2Ul_lowWord_a0c (𝓝[<] 1) (𝓝 0) := by
  have h0 :=
    tendsto_const_nhds (f := 𝓝[<] (1:ℝ)) (x := ((-1*zeta3) : ℝ))
  have h1 :=
    ((tendsto_hpl_of_head_ne_one (u := [zero, zero, one]) (by decide))).const_mul (-2)
  have h2 :=
    ((tendsto_hpl_of_head_ne_one (u := [zero, zero, negOne]) (by decide))).const_mul (4)
  have h3 :=
    (tendsto_log_one).mul (tendsto_hpl_of_head_ne_one (u := [zero, one]) (by decide))
  have h4 :=
    ((tendsto_log_one).mul (tendsto_hpl_of_head_ne_one (u := [zero, negOne]) (by
    decide))).const_mul (-2)
  have h :=
    ((((h0).add h1).add h2).add h3).add h4
  have hz : (-1*zeta3) + (-2*(hpl [zero, zero, one] 1)) + (4*(hpl [zero, zero, negOne] 1)) +
  (0*(hpl [zero, one] 1)) + (-2*(0*(hpl [zero, negOne] 1))) = (0:ℝ) := by
    rw [hpl_zero_zero_one_at_one, hpl_zero_zero_negOne_at_one, hpl_zero_one_at_one,
    hpl_zero_negOne_at_one]
    ring
  rw [hz] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  norm_num [i2P2Ul_lowWord_a0c, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  rw [i2P2Ul_low_norm_010 ht, i2P2Ul_low_norm_0m0 ht]
  all_goals ring

theorem i2P2Ul_move_word_a0c {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_moveG [left, I2UlLetter.zero, right] t 1 = i2P2Ul_lowWord_a0c t :=
  i2P2Ul_moveG_eq_of_derivative (by decide) (by decide)
    (fun s hs => hasDerivAt_i2P2Ul_lowWord_a0c hs) tendsto_i2P2Ul_lowWord_a0c ht

/-- Ordinary HPL expression for the angular word `a10`. -/
@[expose] noncomputable def i2P2Ul_lowWord_a10 (t : ℝ) : ℝ :=
  hplSum (((2*zeta3), []) :: (prepend zero [] ++
    prepend one [((-1*(π^2/6)), []), (-1, [zero, zero]), (-1, [one, zero])] ++ prepend negOne []))
    t

private theorem hasDerivAt_i2P2Ul_lowWord_a10 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt i2P2Ul_lowWord_a10
      (i2P2Ul_moveComb (i2P2Ul_dropCoeffs t (1,0)
        [left, I2UlLetter.one, I2UlLetter.zero]) t 1) t := by
  have hh :=
    hasDerivAt_hplSum_letters ((2*zeta3)) [] [((-1*(π^2/6)), []), (-1, [zero, zero]), (-1, [one,
    zero])] [] ht
  refine hh.congr_deriv ?_
  rw [← i2P2Ul_movePair_one t]
  dsimp only [i2P2Ul_dropCoeffs, List.headD, List.map, i2P2Ul_moveComb]
  norm_num [i2P2Ul_pairCoeff_eq _ _ ht, i2P2Ul_moveCoeff,
    i2P2Ul_moveG_nil, hplSum_cons, hplSum_nil, hpl_nil, zero_mul, mul_zero,
    zero_add, add_zero, sub_self, mul_one]
  rw [i2P2Ul_move_word_a0 ht]
  norm_num [i2P2Ul_lowWord_a0, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]

private theorem tendsto_i2P2Ul_lowWord_a10 : Tendsto i2P2Ul_lowWord_a10 (𝓝[<] 1) (𝓝 0) := by
  have h0 :=
    tendsto_i2P2Ul_H1_H01_remainder
  have h1 :=
    ((tendsto_hpl_of_head_ne_one (u := [zero, zero, one]) (by decide))).const_mul (-1)
  have h2 :=
    ((tendsto_hpl_of_head_ne_one (u := [zero, one, one]) (by decide))).const_mul (-1)
  have h3 :=
    tendsto_const_nhds (f := 𝓝[<] (1:ℝ)) (x := ((2*zeta3) : ℝ))
  have h4 :=
    (tendsto_log_one).mul (tendsto_hpl_of_head_ne_one (u := [zero, one]) (by decide))
  have h5 :=
    ((tendsto_i2P2Ul_H1_pow_mul_log 2)).const_mul (-1/2)
  have h6 :=
    (((tendsto_i2P2Ul_H1_pow_mul_log 1)).mul tendsto_log_one).const_mul (-1/2)
  have h :=
    ((((((h0).add h1).add h2).add h3).add h4).add h5).add h6
  have hz : 0 + (-1*(hpl [zero, zero, one] 1)) + (-1*(hpl [zero, one, one] 1)) + (2*zeta3) +
  (0*(hpl [zero, one] 1)) + (-1/2*0) + (-1/2*(0*0)) = (0:ℝ) := by
    rw [hpl_zero_zero_one_at_one, hpl_zero_one_at_one, hpl_zero_one_one_at_one]
    ring
  rw [hz] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  norm_num [i2P2Ul_lowWord_a10, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  rw [i2P2Ul_low_norm_100 ht, i2P2Ul_low_norm_110 ht]
  all_goals ring

theorem i2P2Ul_move_word_a10 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_moveG [left, I2UlLetter.one, I2UlLetter.zero] t 1 = i2P2Ul_lowWord_a10 t :=
  i2P2Ul_moveG_eq_of_derivative (by decide) (by decide)
    (fun s hs => hasDerivAt_i2P2Ul_lowWord_a10 hs) tendsto_i2P2Ul_lowWord_a10 ht

/-- Ordinary HPL expression for the angular word `a11`. -/
@[expose] noncomputable def i2P2Ul_lowWord_a11 (t : ℝ) : ℝ :=
  hplSum ((zeta3, []) :: (prepend zero [] ++
    prepend one [((-1*(π^2/6)), []), (-1, [one, zero])] ++ prepend negOne [])) t

private theorem hasDerivAt_i2P2Ul_lowWord_a11 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt i2P2Ul_lowWord_a11
      (i2P2Ul_moveComb (i2P2Ul_dropCoeffs t (1,0)
        [left, I2UlLetter.one, I2UlLetter.one]) t 1) t := by
  have hh :=
    hasDerivAt_hplSum_letters (zeta3) [] [((-1*(π^2/6)), []), (-1, [one, zero])] [] ht
  refine hh.congr_deriv ?_
  rw [← i2P2Ul_movePair_one t]
  dsimp only [i2P2Ul_dropCoeffs, List.headD, List.map, i2P2Ul_moveComb]
  norm_num [i2P2Ul_pairCoeff_eq _ _ ht, i2P2Ul_moveCoeff,
    i2P2Ul_moveG_nil, hplSum_cons, hplSum_nil, hpl_nil, zero_mul, mul_zero,
    zero_add, add_zero, sub_self, mul_one]
  rw [i2P2Ul_move_word_a1 ht]
  norm_num [i2P2Ul_lowWord_a1, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]

private theorem tendsto_i2P2Ul_lowWord_a11 : Tendsto i2P2Ul_lowWord_a11 (𝓝[<] 1) (𝓝 0) := by
  have h0 :=
    tendsto_i2P2Ul_H1_H01_remainder
  have h1 :=
    tendsto_const_nhds (f := 𝓝[<] (1:ℝ)) (x := (zeta3 : ℝ))
  have h2 :=
    ((tendsto_hpl_of_head_ne_one (u := [zero, one, one]) (by decide))).const_mul (-1)
  have h3 :=
    ((tendsto_i2P2Ul_H1_pow_mul_log 2)).const_mul (-1/2)
  have h :=
    (((h0).add h1).add h2).add h3
  have hz : 0 + zeta3 + (-1*(hpl [zero, one, one] 1)) + (-1/2*0) = (0:ℝ) := by
    rw [hpl_zero_one_one_at_one]
    ring
  rw [hz] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  norm_num [i2P2Ul_lowWord_a11, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  rw [i2P2Ul_low_norm_110 ht]
  all_goals ring

theorem i2P2Ul_move_word_a11 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_moveG [left, I2UlLetter.one, I2UlLetter.one] t 1 = i2P2Ul_lowWord_a11 t :=
  i2P2Ul_moveG_eq_of_derivative (by decide) (by decide)
    (fun s hs => hasDerivAt_i2P2Ul_lowWord_a11 hs) tendsto_i2P2Ul_lowWord_a11 ht

end QED.ThreeLoopD
