/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlMovingWords0
public import QED.Polylog.ParamHPL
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

/-- Ordinary HPL expression for the angular word `0a`. -/
@[expose] noncomputable def i2P2Ul_lowWord_0a (t : ℝ) : ℝ :=
  hplSum (((π^2/6), []) :: (prepend zero [(1, [zero])] ++
    prepend one [(1, [zero])] ++ prepend negOne [])) t

private theorem hasDerivAt_i2P2Ul_lowWord_0a {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt i2P2Ul_lowWord_0a
      (i2P2Ul_moveComb (i2P2Ul_dropCoeffs t (1,0) [I2UlLetter.zero, left]) t 1) t := by
  have hh :=
    hasDerivAt_hplSum_letters ((π^2/6)) [(1, [zero])] [(1, [zero])] [] ht
  refine hh.congr_deriv ?_
  rw [← i2P2Ul_movePair_one t]
  dsimp only [i2P2Ul_dropCoeffs, List.headD, List.map, i2P2Ul_moveComb]
  norm_num [i2P2Ul_pairCoeff_eq _ _ ht, i2P2Ul_moveCoeff,
    i2P2Ul_moveG_nil, hplSum_cons, hplSum_nil, hpl_nil, zero_mul, mul_zero,
    zero_add, add_zero, sub_self, mul_one]
  rw [i2P2Ul_move_word_a ht]
  norm_num [i2P2Ul_lowWord_a, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  have hn := ht.1.ne'
  have hm := (sub_pos.mpr ht.2).ne'
  have hp : 1+t ≠ 0 := by linarith [ht.1]
  field_simp [hn,hm,hp]
  all_goals ring

private theorem tendsto_i2P2Ul_lowWord_0a : Tendsto i2P2Ul_lowWord_0a (𝓝[<] 1) (𝓝 0) := by
  have h0 :=
    tendsto_const_nhds (f := 𝓝[<] (1:ℝ)) (x := ((π^2/6) : ℝ))
  have h1 :=
    ((tendsto_log_one.pow 2)).const_mul (1/2)
  have h2 :=
    ((tendsto_hpl_of_head_ne_one (u := [zero, one]) (by decide))).const_mul (-1)
  have h3 :=
    (tendsto_i2P2Ul_H1_pow_mul_log 1)
  have h :=
    (((h0).add h1).add h2).add h3
  have hz : (π^2/6) + (1/2*0^2) + (-1*(hpl [zero, one] 1)) + 0 = (0:ℝ) := by
    rw [hpl_zero_one_at_one]
    ring
  rw [hz] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  norm_num [i2P2Ul_lowWord_0a, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  rw [hpl_zero_zero t, i2P2Ul_low_norm_10 ht]
  all_goals ring

theorem i2P2Ul_move_word_0a {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_moveG [I2UlLetter.zero, left] t 1 = i2P2Ul_lowWord_0a t :=
  i2P2Ul_moveG_eq_of_derivative (by decide) (by decide)
    (fun s hs => hasDerivAt_i2P2Ul_lowWord_0a hs) tendsto_i2P2Ul_lowWord_0a ht

/-- Ordinary HPL expression for the angular word `0b`. -/
@[expose] noncomputable def i2P2Ul_lowWord_0b (t : ℝ) : ℝ :=
  hplSum (((π^2/6), []) :: (prepend zero [(4, [zero])] ++
    prepend one [(2, [zero])] ++ prepend negOne [(-2, [zero])])) t

private theorem hasDerivAt_i2P2Ul_lowWord_0b {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt i2P2Ul_lowWord_0b
      (i2P2Ul_moveComb (i2P2Ul_dropCoeffs t (1,0) [I2UlLetter.zero, mid]) t 1) t := by
  have hh :=
    hasDerivAt_hplSum_letters ((π^2/6)) [(4, [zero])] [(2, [zero])] [(-2, [zero])] ht
  refine hh.congr_deriv ?_
  rw [← i2P2Ul_movePair_one t]
  dsimp only [i2P2Ul_dropCoeffs, List.headD, List.map, i2P2Ul_moveComb]
  norm_num [i2P2Ul_pairCoeff_eq _ _ ht, i2P2Ul_moveCoeff,
    i2P2Ul_moveG_nil, hplSum_cons, hplSum_nil, hpl_nil, zero_mul, mul_zero,
    zero_add, add_zero, sub_self, mul_one]
  rw [i2P2Ul_move_word_b ht]
  norm_num [i2P2Ul_lowWord_b, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  have hn := ht.1.ne'
  have hm := (sub_pos.mpr ht.2).ne'
  have hp : 1+t ≠ 0 := by linarith [ht.1]
  field_simp [hn,hm,hp]
  all_goals ring

private theorem tendsto_i2P2Ul_lowWord_0b : Tendsto i2P2Ul_lowWord_0b (𝓝[<] 1) (𝓝 0) := by
  have h0 :=
    tendsto_const_nhds (f := 𝓝[<] (1:ℝ)) (x := ((π^2/6) : ℝ))
  have h1 :=
    ((tendsto_hpl_of_head_ne_one (u := [zero, one]) (by decide))).const_mul (-2)
  have h2 :=
    ((tendsto_hpl_of_head_ne_one (u := [zero, negOne]) (by decide))).const_mul (2)
  have h3 :=
    ((tendsto_log_one.pow 2)).const_mul (2)
  have h4 :=
    ((tendsto_log_one).mul (tendsto_hpl_of_head_ne_one (u := [negOne]) (by decide))).const_mul
    (-2)
  have h5 :=
    ((tendsto_i2P2Ul_H1_pow_mul_log 1)).const_mul (2)
  have h :=
    (((((h0).add h1).add h2).add h3).add h4).add h5
  have hz : (π^2/6) + (-2*(hpl [zero, one] 1)) + (2*(hpl [zero, negOne] 1)) + (2*0^2) +
  (-2*(0*(hpl [negOne] 1))) + (2*0) = (0:ℝ) := by
    rw [hpl_zero_one_at_one, hpl_zero_negOne_at_one, hpl_negOne_at_one]
    ring
  rw [hz] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  norm_num [i2P2Ul_lowWord_0b, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  rw [hpl_zero_zero t, i2P2Ul_low_norm_10 ht, i2P2Ul_low_norm_m0 ht]
  all_goals ring

theorem i2P2Ul_move_word_0b {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_moveG [I2UlLetter.zero, mid] t 1 = i2P2Ul_lowWord_0b t :=
  i2P2Ul_moveG_eq_of_derivative (by decide) (by decide)
    (fun s hs => hasDerivAt_i2P2Ul_lowWord_0b hs) tendsto_i2P2Ul_lowWord_0b ht

/-- Ordinary HPL expression for the angular word `0c`. -/
@[expose] noncomputable def i2P2Ul_lowWord_0c (t : ℝ) : ℝ :=
  hplSum (((-1*(π^2/6)), []) :: (prepend zero [] ++
    prepend one [(-1, [zero])] ++ prepend negOne [])) t

private theorem hasDerivAt_i2P2Ul_lowWord_0c {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt i2P2Ul_lowWord_0c
      (i2P2Ul_moveComb (i2P2Ul_dropCoeffs t (1,0) [I2UlLetter.zero, right]) t 1) t := by
  have hh :=
    hasDerivAt_hplSum_letters ((-1*(π^2/6))) [] [(-1, [zero])] [] ht
  refine hh.congr_deriv ?_
  rw [← i2P2Ul_movePair_one t]
  dsimp only [i2P2Ul_dropCoeffs, List.headD, List.map, i2P2Ul_moveComb]
  norm_num [i2P2Ul_pairCoeff_eq _ _ ht, i2P2Ul_moveCoeff,
    i2P2Ul_moveG_nil, hplSum_cons, hplSum_nil, hpl_nil, zero_mul, mul_zero,
    zero_add, add_zero, sub_self, mul_one]
  rw [i2P2Ul_move_word_c ht]
  norm_num [i2P2Ul_lowWord_c, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]

private theorem tendsto_i2P2Ul_lowWord_0c : Tendsto i2P2Ul_lowWord_0c (𝓝[<] 1) (𝓝 0) := by
  have h0 :=
    (tendsto_hpl_of_head_ne_one (u := [zero, one]) (by decide))
  have h1 :=
    tendsto_const_nhds (f := 𝓝[<] (1:ℝ)) (x := ((-1*(π^2/6)) : ℝ))
  have h2 :=
    ((tendsto_i2P2Ul_H1_pow_mul_log 1)).const_mul (-1)
  have h :=
    ((h0).add h1).add h2
  have hz : (hpl [zero, one] 1) + (-1*(π^2/6)) + (-1*0) = (0:ℝ) := by
    rw [hpl_zero_one_at_one]
    ring
  rw [hz] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  norm_num [i2P2Ul_lowWord_0c, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  rw [i2P2Ul_low_norm_10 ht]
  all_goals ring

theorem i2P2Ul_move_word_0c {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_moveG [I2UlLetter.zero, right] t 1 = i2P2Ul_lowWord_0c t :=
  i2P2Ul_moveG_eq_of_derivative (by decide) (by decide)
    (fun s hs => hasDerivAt_i2P2Ul_lowWord_0c hs) tendsto_i2P2Ul_lowWord_0c ht

/-- Ordinary HPL expression for the angular word `a0`. -/
@[expose] noncomputable def i2P2Ul_lowWord_a0 (t : ℝ) : ℝ :=
  hplSum (((-1*(π^2/6)), []) :: (prepend zero [(-1, [zero])] ++
    prepend one [(-1, [zero])] ++ prepend negOne [])) t

private theorem hasDerivAt_i2P2Ul_lowWord_a0 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt i2P2Ul_lowWord_a0
      (i2P2Ul_moveComb (i2P2Ul_dropCoeffs t (1,0) [left, I2UlLetter.zero]) t 1) t := by
  have hh :=
    hasDerivAt_hplSum_letters ((-1*(π^2/6))) [(-1, [zero])] [(-1, [zero])] [] ht
  refine hh.congr_deriv ?_
  rw [← i2P2Ul_movePair_one t]
  dsimp only [i2P2Ul_dropCoeffs, List.headD, List.map, i2P2Ul_moveComb]
  norm_num [i2P2Ul_pairCoeff_eq _ _ ht, i2P2Ul_moveCoeff,
    i2P2Ul_moveG_nil, hplSum_cons, hplSum_nil, hpl_nil, zero_mul, mul_zero,
    zero_add, add_zero, sub_self, mul_one]
  rw [i2P2Ul_moveG_zero_letter t 1, i2P2Ul_move_word_a ht]
  norm_num [i2P2Ul_lowWord_a, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  have hn := ht.1.ne'
  have hm := (sub_pos.mpr ht.2).ne'
  have hp : 1+t ≠ 0 := by linarith [ht.1]
  field_simp [hn,hm,hp]
  all_goals ring

private theorem tendsto_i2P2Ul_lowWord_a0 : Tendsto i2P2Ul_lowWord_a0 (𝓝[<] 1) (𝓝 0) := by
  have h0 :=
    (tendsto_hpl_of_head_ne_one (u := [zero, one]) (by decide))
  have h1 :=
    tendsto_const_nhds (f := 𝓝[<] (1:ℝ)) (x := ((-1*(π^2/6)) : ℝ))
  have h2 :=
    ((tendsto_log_one.pow 2)).const_mul (-1/2)
  have h3 :=
    ((tendsto_i2P2Ul_H1_pow_mul_log 1)).const_mul (-1)
  have h :=
    (((h0).add h1).add h2).add h3
  have hz : (hpl [zero, one] 1) + (-1*(π^2/6)) + (-1/2*0^2) + (-1*0) = (0:ℝ) := by
    rw [hpl_zero_one_at_one]
    ring
  rw [hz] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  norm_num [i2P2Ul_lowWord_a0, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  rw [hpl_zero_zero t, i2P2Ul_low_norm_10 ht]
  all_goals ring

theorem i2P2Ul_move_word_a0 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_moveG [left, I2UlLetter.zero] t 1 = i2P2Ul_lowWord_a0 t :=
  i2P2Ul_moveG_eq_of_derivative (by decide) (by decide)
    (fun s hs => hasDerivAt_i2P2Ul_lowWord_a0 hs) tendsto_i2P2Ul_lowWord_a0 ht

/-- Ordinary HPL expression for the angular word `a1`. -/
@[expose] noncomputable def i2P2Ul_lowWord_a1 (t : ℝ) : ℝ :=
  hplSum (((-1*(π^2/6)), []) :: (prepend zero [] ++
    prepend one [(-1, [zero])] ++ prepend negOne [])) t

private theorem hasDerivAt_i2P2Ul_lowWord_a1 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt i2P2Ul_lowWord_a1
      (i2P2Ul_moveComb (i2P2Ul_dropCoeffs t (1,0) [left, I2UlLetter.one]) t 1) t := by
  have hh :=
    hasDerivAt_hplSum_letters ((-1*(π^2/6))) [] [(-1, [zero])] [] ht
  refine hh.congr_deriv ?_
  rw [← i2P2Ul_movePair_one t]
  dsimp only [i2P2Ul_dropCoeffs, List.headD, List.map, i2P2Ul_moveComb]
  norm_num [i2P2Ul_pairCoeff_eq _ _ ht, i2P2Ul_moveCoeff,
    i2P2Ul_moveG_nil, hplSum_cons, hplSum_nil, hpl_nil, zero_mul, mul_zero,
    zero_add, add_zero, sub_self, mul_one]
  rw [i2P2Ul_move_word_a ht]
  norm_num [i2P2Ul_lowWord_a, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]

private theorem tendsto_i2P2Ul_lowWord_a1 : Tendsto i2P2Ul_lowWord_a1 (𝓝[<] 1) (𝓝 0) := by
  have h0 :=
    (tendsto_hpl_of_head_ne_one (u := [zero, one]) (by decide))
  have h1 :=
    tendsto_const_nhds (f := 𝓝[<] (1:ℝ)) (x := ((-1*(π^2/6)) : ℝ))
  have h2 :=
    ((tendsto_i2P2Ul_H1_pow_mul_log 1)).const_mul (-1)
  have h :=
    ((h0).add h1).add h2
  have hz : (hpl [zero, one] 1) + (-1*(π^2/6)) + (-1*0) = (0:ℝ) := by
    rw [hpl_zero_one_at_one]
    ring
  rw [hz] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  norm_num [i2P2Ul_lowWord_a1, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  rw [i2P2Ul_low_norm_10 ht]
  all_goals ring

theorem i2P2Ul_move_word_a1 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_moveG [left, I2UlLetter.one] t 1 = i2P2Ul_lowWord_a1 t :=
  i2P2Ul_moveG_eq_of_derivative (by decide) (by decide)
    (fun s hs => hasDerivAt_i2P2Ul_lowWord_a1 hs) tendsto_i2P2Ul_lowWord_a1 ht

/-- Ordinary HPL expression for the angular word `aa`. -/
@[expose] noncomputable def i2P2Ul_lowWord_aa (t : ℝ) : ℝ :=
  hplSum ((0, []) :: (prepend zero [(1, [zero])] ++
    prepend one [] ++ prepend negOne [])) t

private theorem hasDerivAt_i2P2Ul_lowWord_aa {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt i2P2Ul_lowWord_aa
      (i2P2Ul_moveComb (i2P2Ul_dropCoeffs t (1,0) [left, left]) t 1) t := by
  have hh :=
    hasDerivAt_hplSum_letters (0) [(1, [zero])] [] [] ht
  refine hh.congr_deriv ?_
  rw [← i2P2Ul_movePair_one t]
  dsimp only [i2P2Ul_dropCoeffs, List.headD, List.map, i2P2Ul_moveComb]
  norm_num [i2P2Ul_pairCoeff_eq _ _ ht, i2P2Ul_moveCoeff,
    i2P2Ul_moveG_nil, hplSum_cons, hplSum_nil, hpl_nil, zero_mul, mul_zero,
    zero_add, add_zero, sub_self, mul_one]
  rw [i2P2Ul_move_word_a ht]
  norm_num [i2P2Ul_lowWord_a, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  have hn := ht.1.ne'
  have hm := (sub_pos.mpr ht.2).ne'
  have hp : 1+t ≠ 0 := by linarith [ht.1]
  field_simp [hn,hm,hp]
  all_goals ring

private theorem tendsto_i2P2Ul_lowWord_aa : Tendsto i2P2Ul_lowWord_aa (𝓝[<] 1) (𝓝 0) := by
  have h0 :=
    ((tendsto_log_one.pow 2)).const_mul (1/2)
  have h :=
    h0
  have hz : (1/2*0^2) = (0:ℝ) := by
    ring
  rw [hz] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  norm_num [i2P2Ul_lowWord_aa, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  rw [hpl_zero_zero t]
  all_goals ring

theorem i2P2Ul_move_word_aa {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_moveG [left, left] t 1 = i2P2Ul_lowWord_aa t :=
  i2P2Ul_moveG_eq_of_derivative (by decide) (by decide)
    (fun s hs => hasDerivAt_i2P2Ul_lowWord_aa hs) tendsto_i2P2Ul_lowWord_aa ht

/-- Ordinary HPL expression for the angular word `ab`. -/
@[expose] noncomputable def i2P2Ul_lowWord_ab (t : ℝ) : ℝ :=
  hplSum (((-1*(π^2/6)), []) :: (prepend zero [(3, [zero])] ++
    prepend one [] ++ prepend negOne [(-2, [zero])])) t

private theorem hasDerivAt_i2P2Ul_lowWord_ab {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt i2P2Ul_lowWord_ab
      (i2P2Ul_moveComb (i2P2Ul_dropCoeffs t (1,0) [left, mid]) t 1) t := by
  have hh :=
    hasDerivAt_hplSum_letters ((-1*(π^2/6))) [(3, [zero])] [] [(-2, [zero])] ht
  refine hh.congr_deriv ?_
  rw [← i2P2Ul_movePair_one t]
  dsimp only [i2P2Ul_dropCoeffs, List.headD, List.map, i2P2Ul_moveComb]
  norm_num [i2P2Ul_pairCoeff_eq _ _ ht, i2P2Ul_moveCoeff,
    i2P2Ul_moveG_nil, hplSum_cons, hplSum_nil, hpl_nil, zero_mul, mul_zero,
    zero_add, add_zero, sub_self, mul_one]
  rw [i2P2Ul_move_word_a ht, i2P2Ul_move_word_b ht]
  norm_num [i2P2Ul_lowWord_a, i2P2Ul_lowWord_b, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  have hn := ht.1.ne'
  have hm := (sub_pos.mpr ht.2).ne'
  have hp : 1+t ≠ 0 := by linarith [ht.1]
  field_simp [hn,hm,hp]
  all_goals ring

private theorem tendsto_i2P2Ul_lowWord_ab : Tendsto i2P2Ul_lowWord_ab (𝓝[<] 1) (𝓝 0) := by
  have h0 :=
    tendsto_const_nhds (f := 𝓝[<] (1:ℝ)) (x := ((-1*(π^2/6)) : ℝ))
  have h1 :=
    ((tendsto_hpl_of_head_ne_one (u := [zero, negOne]) (by decide))).const_mul (2)
  have h2 :=
    ((tendsto_log_one.pow 2)).const_mul (3/2)
  have h3 :=
    ((tendsto_log_one).mul (tendsto_hpl_of_head_ne_one (u := [negOne]) (by decide))).const_mul
    (-2)
  have h :=
    (((h0).add h1).add h2).add h3
  have hz : (-1*(π^2/6)) + (2*(hpl [zero, negOne] 1)) + (3/2*0^2) + (-2*(0*(hpl [negOne] 1))) =
  (0:ℝ) := by
    rw [hpl_zero_negOne_at_one, hpl_negOne_at_one]
    ring
  rw [hz] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  norm_num [i2P2Ul_lowWord_ab, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  rw [hpl_zero_zero t, i2P2Ul_low_norm_m0 ht]
  all_goals ring

theorem i2P2Ul_move_word_ab {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_moveG [left, mid] t 1 = i2P2Ul_lowWord_ab t :=
  i2P2Ul_moveG_eq_of_derivative (by decide) (by decide)
    (fun s hs => hasDerivAt_i2P2Ul_lowWord_ab hs) tendsto_i2P2Ul_lowWord_ab ht

end QED.ThreeLoopD
