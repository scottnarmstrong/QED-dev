/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlMovingCoeff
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

/-- Ordinary HPL expression for the angular word `a`. -/
@[expose] noncomputable def i2P2Ul_lowWord_a (t : ℝ) : ℝ :=
  hplSum ((0, []) :: (prepend zero [(-1, [])] ++
    prepend one [] ++ prepend negOne [])) t

private theorem hasDerivAt_i2P2Ul_lowWord_a {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt i2P2Ul_lowWord_a
      (i2P2Ul_moveComb (i2P2Ul_dropCoeffs t (1,0) [left]) t 1) t := by
  have hh :=
    hasDerivAt_hplSum_letters (0) [(-1, [])] [] [] ht
  refine hh.congr_deriv ?_
  rw [← i2P2Ul_movePair_one t]
  dsimp only [i2P2Ul_dropCoeffs, List.headD, List.map, i2P2Ul_moveComb]
  norm_num [i2P2Ul_pairCoeff_eq _ _ ht, i2P2Ul_moveCoeff,
    i2P2Ul_moveG_nil, hplSum_cons, hplSum_nil, hpl_nil, zero_mul, mul_zero,
    zero_add, add_zero, sub_self, mul_one]
  have hn := ht.1.ne'
  have hm := (sub_pos.mpr ht.2).ne'
  have hp : 1+t ≠ 0 := by linarith [ht.1]
  field_simp [hn,hm,hp]
  all_goals ring

private theorem tendsto_i2P2Ul_lowWord_a : Tendsto i2P2Ul_lowWord_a (𝓝[<] 1) (𝓝 0) := by
  have h0 :=
    (tendsto_log_one).const_mul (-1)
  have h :=
    h0
  have hz : Tendsto (fun t => (-1*(log t)))
      (𝓝[<] (1:ℝ)) (𝓝 (0:ℝ)) := by
    convert h using 1
    ring
  refine hz.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  norm_num [i2P2Ul_lowWord_a, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  rw [hpl_zero t]

theorem i2P2Ul_move_word_a {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_moveG [left] t 1 = i2P2Ul_lowWord_a t :=
  i2P2Ul_moveG_eq_of_derivative (by decide) (by decide)
    (fun s hs => hasDerivAt_i2P2Ul_lowWord_a hs) tendsto_i2P2Ul_lowWord_a ht

/-- Ordinary HPL expression for the angular word `b`. -/
@[expose] noncomputable def i2P2Ul_lowWord_b (t : ℝ) : ℝ :=
  hplSum ((0, []) :: (prepend zero [(-2, [])] ++
    prepend one [] ++ prepend negOne [])) t

private theorem hasDerivAt_i2P2Ul_lowWord_b {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt i2P2Ul_lowWord_b
      (i2P2Ul_moveComb (i2P2Ul_dropCoeffs t (1,0) [mid]) t 1) t := by
  have hh :=
    hasDerivAt_hplSum_letters (0) [(-2, [])] [] [] ht
  refine hh.congr_deriv ?_
  rw [← i2P2Ul_movePair_one t]
  dsimp only [i2P2Ul_dropCoeffs, List.headD, List.map, i2P2Ul_moveComb]
  norm_num [i2P2Ul_pairCoeff_eq _ _ ht, i2P2Ul_moveCoeff,
    i2P2Ul_moveG_nil, hplSum_cons, hplSum_nil, hpl_nil, zero_mul, mul_zero,
    zero_add, add_zero, sub_self, mul_one]
  have hn := ht.1.ne'
  have hm := (sub_pos.mpr ht.2).ne'
  have hp : 1+t ≠ 0 := by linarith [ht.1]
  field_simp [hn,hm,hp]
  all_goals ring

private theorem tendsto_i2P2Ul_lowWord_b : Tendsto i2P2Ul_lowWord_b (𝓝[<] 1) (𝓝 0) := by
  have h0 :=
    (tendsto_log_one).const_mul (-2)
  have h :=
    h0
  have hz : Tendsto (fun t => (-2*(log t)))
      (𝓝[<] (1:ℝ)) (𝓝 (0:ℝ)) := by
    convert h using 1
    ring
  refine hz.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  norm_num [i2P2Ul_lowWord_b, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  rw [hpl_zero t]

theorem i2P2Ul_move_word_b {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_moveG [mid] t 1 = i2P2Ul_lowWord_b t :=
  i2P2Ul_moveG_eq_of_derivative (by decide) (by decide)
    (fun s hs => hasDerivAt_i2P2Ul_lowWord_b hs) tendsto_i2P2Ul_lowWord_b ht

/-- Ordinary HPL expression for the angular word `c`. -/
@[expose] noncomputable def i2P2Ul_lowWord_c (t : ℝ) : ℝ :=
  hplSum ((0, []) :: (prepend zero [(1, [])] ++
    prepend one [] ++ prepend negOne [])) t

private theorem hasDerivAt_i2P2Ul_lowWord_c {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt i2P2Ul_lowWord_c
      (i2P2Ul_moveComb (i2P2Ul_dropCoeffs t (1,0) [right]) t 1) t := by
  have hh :=
    hasDerivAt_hplSum_letters (0) [(1, [])] [] [] ht
  refine hh.congr_deriv ?_
  rw [← i2P2Ul_movePair_one t]
  dsimp only [i2P2Ul_dropCoeffs, List.headD, List.map, i2P2Ul_moveComb]
  norm_num [i2P2Ul_pairCoeff_eq _ _ ht, i2P2Ul_moveCoeff,
    i2P2Ul_moveG_nil, hplSum_cons, hplSum_nil, hpl_nil, zero_mul, mul_zero,
    zero_add, add_zero, sub_self, mul_one]
  have hn := ht.1.ne'
  have hm := (sub_pos.mpr ht.2).ne'
  have hp : 1+t ≠ 0 := by linarith [ht.1]
  field_simp [hn,hm,hp]

private theorem tendsto_i2P2Ul_lowWord_c : Tendsto i2P2Ul_lowWord_c (𝓝[<] 1) (𝓝 0) := by
  have h0 :=
    tendsto_log_one
  have h :=
    h0
  have hz : Tendsto (fun t => (log t))
      (𝓝[<] (1:ℝ)) (𝓝 (0:ℝ)) := by
    convert h using 1
  refine hz.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  norm_num [i2P2Ul_lowWord_c, hplSum_cons, hplSum_nil, hplSum_append,
    prepend_cons, prepend_nil, hpl_nil]
  rw [hpl_zero t]

theorem i2P2Ul_move_word_c {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_moveG [right] t 1 = i2P2Ul_lowWord_c t :=
  i2P2Ul_moveG_eq_of_derivative (by decide) (by decide)
    (fun s hs => hasDerivAt_i2P2Ul_lowWord_c hs) tendsto_i2P2Ul_lowWord_c ht

end QED.ThreeLoopD
