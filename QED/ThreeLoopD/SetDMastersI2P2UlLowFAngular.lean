/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlLowFWords
public import QED.Polylog.HPLBasic
import QED.ThreeLoopD.SetDMastersI2P2UlMovingWords7
import QED.Polylog.HPLShuffle
import QED.Polylog.ParamHPL

/-!
# Ordinary HPL form of the lower angular moment

Substitute the moving-word values and shuffle the remaining ordinary
products. The logarithms of the four scale factors are weight one.
-/

public section

open Set Real QED.Polylog QED.Polylog.HPL QED.Polylog.ParamHPL
open QED.Polylog.HPL.Letter

namespace QED.ThreeLoopD

/-- The lower angular moment as an ordinary HPL combination. -/
@[expose] noncomputable def i2P2Ul_lowF_HPL (t : ℝ) : ℝ :=
  (zeta3+(-2*(π^2/6))) + ((-2*(π^2/6)))*hpl [zero] t + ((4*(π^2/6)))*hpl [negOne] t + (-4)*hpl
  [zero, one] t + (4)*hpl [zero, negOne] t + (-8)*hpl [negOne, zero] t + (4)*hpl [zero, zero,
  negOne] t + (4)*hpl [zero, one, one] t + (4)*hpl [zero, one, negOne] t + (4)*hpl [zero, negOne,
  one] t + (-12)*hpl [zero, negOne, negOne] t + (-12)*hpl [negOne, zero, zero] t + (8)*hpl
  [negOne, zero, negOne] t + (16)*hpl [negOne, negOne, zero] t

theorem i2P2Ul_lowF_eq_hpl {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_lowF t = i2P2Ul_lowF_HPL t := by
  rw [i2P2Ul_lowF_words ht]
  simp only [i2P2Ul_lowFWords,i2P2Ul_movePrepend,List.map_cons,List.map_nil,
    i2P2Ul_moveComb_cons,i2P2Ul_moveComb_nil]
  obtain ⟨eqQ,eqR,eqL,eqD⟩ := i2P2Ul_low_const_logs ht
  rw [eqQ,eqR,eqL,eqD]
  rw [i2P2Ul_move_word_a ht, i2P2Ul_move_word_a0 ht, i2P2Ul_move_word_a00 ht, i2P2Ul_move_word_a01
  ht, i2P2Ul_move_word_a0a ht, i2P2Ul_move_word_a0b ht, i2P2Ul_move_word_a0c ht,
  i2P2Ul_move_word_a1 ht, i2P2Ul_move_word_a10 ht, i2P2Ul_move_word_a11 ht, i2P2Ul_move_word_a1a
  ht, i2P2Ul_move_word_a1b ht, i2P2Ul_move_word_a1c ht, i2P2Ul_move_word_aa ht,
  i2P2Ul_move_word_aa0 ht, i2P2Ul_move_word_aa1 ht, i2P2Ul_move_word_aaa ht, i2P2Ul_move_word_aab
  ht, i2P2Ul_move_word_aac ht, i2P2Ul_move_word_ab ht, i2P2Ul_move_word_ab0 ht,
  i2P2Ul_move_word_ab1 ht, i2P2Ul_move_word_aba ht, i2P2Ul_move_word_abb ht, i2P2Ul_move_word_ac
  ht, i2P2Ul_move_word_ac0 ht, i2P2Ul_move_word_ac1 ht, i2P2Ul_move_word_aca ht,
  i2P2Ul_move_word_acc ht]
  simp only [i2P2Ul_lowWord_a, i2P2Ul_lowWord_a0, i2P2Ul_lowWord_a00, i2P2Ul_lowWord_a01,
  i2P2Ul_lowWord_a0a, i2P2Ul_lowWord_a0b, i2P2Ul_lowWord_a0c, i2P2Ul_lowWord_a1,
  i2P2Ul_lowWord_a10, i2P2Ul_lowWord_a11, i2P2Ul_lowWord_a1a, i2P2Ul_lowWord_a1b,
  i2P2Ul_lowWord_a1c, i2P2Ul_lowWord_aa, i2P2Ul_lowWord_aa0, i2P2Ul_lowWord_aa1,
  i2P2Ul_lowWord_aaa, i2P2Ul_lowWord_aab, i2P2Ul_lowWord_aac, i2P2Ul_lowWord_ab,
  i2P2Ul_lowWord_ab0, i2P2Ul_lowWord_ab1, i2P2Ul_lowWord_aba, i2P2Ul_lowWord_abb,
  i2P2Ul_lowWord_ac, i2P2Ul_lowWord_ac0, i2P2Ul_lowWord_ac1, i2P2Ul_lowWord_aca,
  i2P2Ul_lowWord_acc, i2P2Ul_lowF_HPL,
    hplSum_cons,hplSum_nil,hplSum_append,prepend_cons,prepend_nil,hpl_nil]
  have h_0_0 := hpl_mul_hpl [zero] [zero] ht
  simp [shuffle,shuffleAux] at h_0_0
  have h_0_00 := hpl_mul_hpl [zero] [zero, zero] ht
  simp [shuffle,shuffleAux] at h_0_00
  have h_0_10 := hpl_mul_hpl [zero] [one, zero] ht
  simp [shuffle,shuffleAux] at h_0_10
  have h_00_m := hpl_mul_hpl [zero, zero] [negOne] ht
  simp [shuffle,shuffleAux] at h_00_m
  have h_0_m0 := hpl_mul_hpl [zero] [negOne, zero] ht
  simp [shuffle,shuffleAux] at h_0_m0
  have h_0_m := hpl_mul_hpl [zero] [negOne] ht
  simp [shuffle,shuffleAux] at h_0_m
  have h_0m_m := hpl_mul_hpl [zero, negOne] [negOne] ht
  simp [shuffle,shuffleAux] at h_0m_m
  have h_m_m0 := hpl_mul_hpl [negOne] [negOne, zero] ht
  simp [shuffle,shuffleAux] at h_m_m0
  have h_0_1 := hpl_mul_hpl [zero] [one] ht
  simp [shuffle,shuffleAux] at h_0_1
  have h_1_10 := hpl_mul_hpl [one] [one, zero] ht
  simp [shuffle,shuffleAux] at h_1_10
  have h_1_m0 := hpl_mul_hpl [one] [negOne, zero] ht
  simp [shuffle,shuffleAux] at h_1_m0
  have h_01_1 := hpl_mul_hpl [zero, one] [one] ht
  simp [shuffle,shuffleAux] at h_01_1
  have h_01_m := hpl_mul_hpl [zero, one] [negOne] ht
  simp [shuffle,shuffleAux] at h_01_m
  linear_combination ((-5 + (hpl [one] t) + (9*(hpl [negOne] t)) + (-9/4*(hpl [zero] t))))*h_0_0 +
  (5/2)*h_0_00 + (-1)*h_0_10 + (4)*h_00_m + (-13)*h_0_m0 + ((4 + (-6*(hpl [negOne] t))))*h_0_m +
  (-6)*h_0m_m + (14)*h_m_m0 + ((-4 + (2*(hpl [one] t)) + (4*(hpl [negOne] t))))*h_0_1 +
  (-2)*h_1_10 + (-4)*h_1_m0 + (2)*h_01_1 + (4)*h_01_m

end QED.ThreeLoopD
