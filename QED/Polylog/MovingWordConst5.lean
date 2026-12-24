/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPLValues5
public import QED.Polylog.MovingWordConst

/-!
# Values at infinity of words in the letters `0`, `1` of weight four and five (generated)

The name of a theorem lists the letters, as in `MovingWordConst`. The words of weight five that
begin with `0` follow from shuffle products and from the values at `1` of harmonic polylogarithms.
-/

@[expose] public section

open Set Real QED.Polylog.HPL QED.Polylog.HPL.Letter

namespace QED.Polylog

/-- Expand a shuffle product. -/
local macro "w5_mul" h:ident : tactic =>
  `(tactic| simp [shuffle, shuffleAux, mwordInf_c0, mwordInf_c1, mwordInf_c01, mwordInf_c001,
      mwordInf_c010, mwordInf_c011] at $h:ident)

/-- Expand a difference of words. -/
local macro "w5_sub" h:ident : tactic =>
  `(tactic| simp [mwordBit, mwordSubst, hpl_zero_zero_zero_zero_one_at_one,
      hpl_zero_zero_zero_one_one_at_one, hpl_zero_zero_one_zero_one_at_one,
      hpl_zero_one_zero_zero_one_at_one, hpl_zero_zero_one_one_one_at_one,
      hpl_zero_one_zero_one_one_at_one, hpl_zero_one_one_zero_one_at_one,
      hpl_zero_one_one_one_one_at_one] at $h:ident)

theorem mwordInf_c100 : mwordInf [1, 0, 0] = 0 := by
  have h := mwordInf_mul [1] [0, 0] (by simp) (by simp)
  w5_mul h
  linarith

theorem mwordInf_c101 : mwordInf [1, 0, 1] = -2 * zeta3 := by
  have h := mwordInf_mul [1] [0, 1] (by simp) (by simp)
  w5_mul h
  linarith

theorem mwordInf_c110 : mwordInf [1, 1, 0] = zeta3 := by
  have h := mwordInf_mul [1] [1, 0] (by simp) (by simp)
  w5_mul h
  linarith [mwordInf_c101]

theorem mwordInf_c1000 : mwordInf [1, 0, 0, 0] = -7 * (π ^ 4 / 360) := by
  have h := mwordInf_mul [1] [0, 0, 0] (by simp) (by simp)
  w5_mul h
  linarith [mwordInf_c0100, mwordInf_c0010, mwordInf_c0001]

theorem mwordInf_c1001 : mwordInf [1, 0, 0, 1] = -5 * (π ^ 4 / 360) := by
  have h := mwordInf_mul [1] [0, 0, 1] (by simp) (by simp)
  w5_mul h
  linarith [mwordInf_c0101, mwordInf_c0011]

theorem mwordInf_c1010 : mwordInf [1, 0, 1, 0] = -9 * (π ^ 4 / 360) := by
  have h := mwordInf_mul [1] [0, 1, 0] (by simp) (by simp)
  w5_mul h
  linarith [mwordInf_c0101, mwordInf_c0110]

theorem mwordInf_c1011 : mwordInf [1, 0, 1, 1] = -12 * (π ^ 4 / 360) := by
  have h := mwordInf_mul [1] [0, 1, 1] (by simp) (by simp)
  w5_mul h
  linarith [mwordInf_c0111]

theorem mwordInf_c1100 : mwordInf [1, 1, 0, 0] = 7 * (π ^ 4 / 360) := by
  have h := mwordInf_mul [1] [1, 0, 0] (by simp) (by simp)
  w5_mul h
  linarith [mwordInf_c1010, mwordInf_c1001, mwordInf_c100]

theorem mwordInf_c1101 : mwordInf [1, 1, 0, 1] = 12 * (π ^ 4 / 360) := by
  have h := mwordInf_mul [1] [1, 0, 1] (by simp) (by simp)
  w5_mul h
  linarith [mwordInf_c1011, mwordInf_c101]

theorem mwordInf_c1110 : mwordInf [1, 1, 1, 0] = -4 * (π ^ 4 / 360) := by
  have h := mwordInf_mul [1] [1, 1, 0] (by simp) (by simp)
  w5_mul h
  linarith [mwordInf_c1101, mwordInf_c110]

private theorem w5_mul_01_001 : 6 * mwordInf [0, 0, 0, 1, 1] + 3 * mwordInf [0, 0, 1, 0, 1] +
    mwordInf [0, 1, 0, 0, 1] = 0 := by
  have h := mwordInf_mul [0, 1] [0, 0, 1] (by simp) (by simp)
  w5_mul h
  linarith

private theorem w5_mul_01_010 : 2 * mwordInf [0, 0, 1, 0, 1] + 4 * mwordInf [0, 0, 1, 1, 0] + 2 *
    mwordInf [0, 1, 0, 0, 1] + 2 * mwordInf [0, 1, 0, 1, 0] = 0 := by
  have h := mwordInf_mul [0, 1] [0, 1, 0] (by simp) (by simp)
  w5_mul h
  linarith

private theorem w5_mul_01_011 : 6 * mwordInf [0, 0, 1, 1, 1] + 3 * mwordInf [0, 1, 0, 1, 1] +
    mwordInf [0, 1, 1, 0, 1] = 1 / 6 * (π ^ 2 * zeta3) := by
  have h := mwordInf_mul [0, 1] [0, 1, 1] (by simp) (by simp)
  w5_mul h
  linarith

private theorem w5_mul_01_101 : 2 * mwordInf [0, 1, 0, 1, 1] + 2 * mwordInf [0, 1, 1, 0, 1] + 4 *
    mwordInf [1, 0, 0, 1, 1] + 2 * mwordInf [1, 0, 1, 0, 1] = -1 / 3 * (π ^ 2 * zeta3) := by
  have h := mwordInf_mul [0, 1] [1, 0, 1] (by simp) (by simp)
  rw [mwordInf_c101] at h
  w5_mul h
  linarith

private theorem w5_mul_0_0001 : 4 * mwordInf [0, 0, 0, 0, 1] + mwordInf [0, 0, 0, 1, 0] = 0 := by
  have h := mwordInf_mul [0] [0, 0, 0, 1] (by simp) (by simp)
  w5_mul h
  linarith

private theorem w5_mul_0_0010 : 3 * mwordInf [0, 0, 0, 1, 0] + 2 * mwordInf [0, 0, 1, 0, 0] = 0 :=
    by
  have h := mwordInf_mul [0] [0, 0, 1, 0] (by simp) (by simp)
  w5_mul h
  linarith

private theorem w5_mul_0_0011 : 3 * mwordInf [0, 0, 0, 1, 1] + mwordInf [0, 0, 1, 0, 1] + mwordInf
    [0, 0, 1, 1, 0] = 0 := by
  have h := mwordInf_mul [0] [0, 0, 1, 1] (by simp) (by simp)
  w5_mul h
  linarith

private theorem w5_mul_0_0101 : 2 * mwordInf [0, 0, 1, 0, 1] + 2 * mwordInf [0, 1, 0, 0, 1] +
    mwordInf [0, 1, 0, 1, 0] = 0 := by
  have h := mwordInf_mul [0] [0, 1, 0, 1] (by simp) (by simp)
  w5_mul h
  linarith

private theorem w5_mul_0_0110 : 2 * mwordInf [0, 0, 1, 1, 0] + mwordInf [0, 1, 0, 1, 0] + 2 *
    mwordInf [0, 1, 1, 0, 0] = 0 := by
  have h := mwordInf_mul [0] [0, 1, 1, 0] (by simp) (by simp)
  w5_mul h
  linarith

private theorem w5_mul_0_1001 : mwordInf [0, 1, 0, 0, 1] + 3 * mwordInf [1, 0, 0, 0, 1] + mwordInf
    [1, 0, 0, 1, 0] = 0 := by
  have h := mwordInf_mul [0] [1, 0, 0, 1] (by simp) (by simp)
  w5_mul h
  linarith

private theorem w5_mul_0_1011 : mwordInf [0, 1, 0, 1, 1] + 2 * mwordInf [1, 0, 0, 1, 1] + mwordInf
    [1, 0, 1, 0, 1] + mwordInf [1, 0, 1, 1, 0] = 0 := by
  have h := mwordInf_mul [0] [1, 0, 1, 1] (by simp) (by simp)
  w5_mul h
  linarith

private theorem w5_mul_1_0001 : 2 * mwordInf [0, 0, 0, 1, 1] + mwordInf [0, 0, 1, 0, 1] + mwordInf
    [0, 1, 0, 0, 1] + mwordInf [1, 0, 0, 0, 1] = 0 := by
  have h := mwordInf_mul [1] [0, 0, 0, 1] (by simp) (by simp)
  w5_mul h
  linarith

private theorem w5_mul_1_0010 : mwordInf [0, 0, 1, 0, 1] + 2 * mwordInf [0, 0, 1, 1, 0] + mwordInf
    [0, 1, 0, 1, 0] + mwordInf [1, 0, 0, 1, 0] = 0 := by
  have h := mwordInf_mul [1] [0, 0, 1, 0] (by simp) (by simp)
  w5_mul h
  linarith

private theorem w5_mul_1_0101 : 2 * mwordInf [0, 1, 0, 1, 1] + 2 * mwordInf [0, 1, 1, 0, 1] +
    mwordInf [1, 0, 1, 0, 1] = 0 := by
  have h := mwordInf_mul [1] [0, 1, 0, 1] (by simp) (by simp)
  w5_mul h
  linarith

private theorem w5_mul_1_0110 : mwordInf [0, 1, 1, 0, 1] + 3 * mwordInf [0, 1, 1, 1, 0] + mwordInf
    [1, 0, 1, 1, 0] = 0 := by
  have h := mwordInf_mul [1] [0, 1, 1, 0] (by simp) (by simp)
  w5_mul h
  linarith

private theorem w5_mul_1_1001 : 2 * mwordInf [1, 0, 0, 1, 1] + mwordInf [1, 0, 1, 0, 1] + 2 *
    mwordInf [1, 1, 0, 0, 1] = 0 := by
  have h := mwordInf_mul [1] [1, 0, 0, 1] (by simp) (by simp)
  w5_mul h
  linarith

private theorem w5_mul_1_1011 : 3 * mwordInf [1, 0, 1, 1, 1] + 2 * mwordInf [1, 1, 0, 1, 1] = 0 :=
    by
  have h := mwordInf_mul [1] [1, 0, 1, 1] (by simp) (by simp)
  w5_mul h
  linarith

private theorem w5_mul_1_1101 : 2 * mwordInf [1, 1, 0, 1, 1] + 3 * mwordInf [1, 1, 1, 0, 1] = 0 :=
    by
  have h := mwordInf_mul [1] [1, 1, 0, 1] (by simp) (by simp)
  w5_mul h
  linarith

private theorem w5_mul_1_1111 : 5 * mwordInf [1, 1, 1, 1, 1] = 0 := by
  have h := mwordInf_mul [1] [1, 1, 1, 1] (by simp) (by simp)
  w5_mul h
  linarith

private theorem w5_sub_000 : mwordInf [0, 0, 0, 0, 1] - mwordInf [1, 0, 0, 0, 1] = 4 * zeta5 := by
  have h := mwordInf_sub [false, false, false]
  w5_sub h
  linarith

private theorem w5_sub_001 : mwordInf [0, 0, 0, 1, 1] - mwordInf [1, 0, 0, 1, 1] = -1 / 2 * zeta5
    + 1 / 6 * (π ^ 2 * zeta3) := by
  have h := mwordInf_sub [false, false, true]
  w5_sub h
  linarith

private theorem w5_sub_010 : mwordInf [0, 0, 1, 0, 1] - mwordInf [1, 0, 1, 0, 1] = 2 * zeta5 := by
  have h := mwordInf_sub [false, true, false]
  w5_sub h
  linarith

private theorem w5_sub_011 : mwordInf [0, 0, 1, 1, 1] - mwordInf [1, 0, 1, 1, 1] = 3 * zeta5 + -1
    / 6 * (π ^ 2 * zeta3) := by
  have h := mwordInf_sub [false, true, true]
  w5_sub h
  linarith

private theorem w5_sub_100 : mwordInf [0, 1, 0, 0, 1] - mwordInf [1, 1, 0, 0, 1] = 9 / 2 * zeta5 +
    -1 / 6 * (π ^ 2 * zeta3) := by
  have h := mwordInf_sub [true, false, false]
  w5_sub h
  linarith

private theorem w5_sub_101 : mwordInf [0, 1, 0, 1, 1] - mwordInf [1, 1, 0, 1, 1] = -9 / 2 * zeta5
    + 1 / 2 * (π ^ 2 * zeta3) := by
  have h := mwordInf_sub [true, false, true]
  w5_sub h
  linarith

private theorem w5_sub_110 : mwordInf [0, 1, 1, 0, 1] - mwordInf [1, 1, 1, 0, 1] = 11 / 2 * zeta5
    + -1 / 3 * (π ^ 2 * zeta3) := by
  have h := mwordInf_sub [true, true, false]
  w5_sub h
  linarith

private theorem w5_sub_111 : mwordInf [0, 1, 1, 1, 1] - mwordInf [1, 1, 1, 1, 1] = 1 * zeta5 := by
  have h := mwordInf_sub [true, true, true]
  w5_sub h
  linarith

theorem mwordInf_c00001 : mwordInf [0, 0, 0, 0, 1] = 0 := by
  linear_combination 1 / 5 * w5_mul_0_1001 + 2 / 5 * w5_mul_1_0001 + (-1 / 5) * w5_mul_1_0010 +
    (-2 / 5) * w5_mul_1_1001 + 1 / 10 * w5_mul_01_010 + 1 * w5_sub_000 + (-4 / 5) * w5_sub_001 +
    (-2 / 5) * w5_sub_010 + (-4 / 5) * w5_sub_100

theorem mwordInf_c00010 : mwordInf [0, 0, 0, 1, 0] = 0 := by
  linear_combination 1 * w5_mul_0_0001 + (-4 / 5) * w5_mul_0_1001 + (-8 / 5) * w5_mul_1_0001 + 4 /
    5 * w5_mul_1_0010 + 8 / 5 * w5_mul_1_1001 + (-2 / 5) * w5_mul_01_010 + (-4) * w5_sub_000 + 16
    / 5 * w5_sub_001 + 8 / 5 * w5_sub_010 + 16 / 5 * w5_sub_100

theorem mwordInf_c00011 : mwordInf [0, 0, 0, 1, 1] = 1 * zeta5 + 1 / 6 * (π ^ 2 * zeta3) := by
  linear_combination (-1 / 2) * w5_mul_1_0101 + 1 / 5 * w5_mul_1_1011 + 1 / 5 * w5_mul_1_1101 +
    (-1 / 10) * w5_mul_01_011 + 1 / 4 * w5_mul_01_101 + 1 * w5_sub_001 + 3 / 5 * w5_sub_011 + 4 /
    5 * w5_sub_101 + 3 / 5 * w5_sub_110

theorem mwordInf_c00100 : mwordInf [0, 0, 1, 0, 0] = 0 := by
  linear_combination (-3 / 2) * w5_mul_0_0001 + 1 / 2 * w5_mul_0_0010 + 6 / 5 * w5_mul_0_1001 + 12
    / 5 * w5_mul_1_0001 + (-6 / 5) * w5_mul_1_0010 + (-12 / 5) * w5_mul_1_1001 + 3 / 5 *
    w5_mul_01_010 + 6 * w5_sub_000 + (-24 / 5) * w5_sub_001 + (-12 / 5) * w5_sub_010 + (-24 / 5) *
    w5_sub_100

theorem mwordInf_c00101 : mwordInf [0, 0, 1, 0, 1] = -4 * zeta5 + -1 / 3 * (π ^ 2 * zeta3) := by
  linear_combination 1 * w5_mul_1_0101 + (-1 / 6) * w5_mul_1_1001 + (-7 / 15) * w5_mul_1_1011 +
    (-7 / 15) * w5_mul_1_1101 + 1 / 3 * w5_mul_01_001 + 7 / 30 * w5_mul_01_011 + (-5 / 12) *
    w5_mul_01_101 + (-2) * w5_sub_001 + (-7 / 5) * w5_sub_011 + (-1 / 3) * w5_sub_100 + (-28 / 15)
    * w5_sub_101 + (-7 / 5) * w5_sub_110

theorem mwordInf_c00110 : mwordInf [0, 0, 1, 1, 0] = 1 * zeta5 + -1 / 6 * (π ^ 2 * zeta3) := by
  linear_combination 3 / 5 * w5_mul_0_0011 + (-1 / 5) * w5_mul_0_0101 + 1 / 2 * w5_mul_1_0101 + 1
    / 10 * w5_mul_1_1001 + 1 / 10 * w5_mul_01_010 + (-1 / 2) * w5_mul_01_101 + (-9 / 5) *
    w5_sub_001 + (-2 / 5) * w5_sub_010 + 1 / 5 * w5_sub_100

theorem mwordInf_c00111 : mwordInf [0, 0, 1, 1, 1] = -1 * zeta5 + -1 / 6 * (π ^ 2 * zeta3) := by
  linear_combination (-7 / 15) * w5_mul_1_1011 + (-2 / 15) * w5_mul_1_1101 + 2 / 5 * w5_mul_01_011
    + (-7 / 5) * w5_sub_011 + (-6 / 5) * w5_sub_101 + (-2 / 5) * w5_sub_110

theorem mwordInf_c01001 : mwordInf [0, 1, 0, 0, 1] = 6 * zeta5 := by
  linear_combination 3 / 5 * w5_mul_1_1001 + (-1 / 5) * w5_mul_01_001 + 6 / 5 * w5_sub_001 + 3 / 5
    * w5_sub_010 + 6 / 5 * w5_sub_100

theorem mwordInf_c01010 : mwordInf [0, 1, 0, 1, 0] = -4 * zeta5 + 2 / 3 * (π ^ 2 * zeta3) := by
  linear_combination 1 * w5_mul_0_0101 + (-2) * w5_mul_1_0101 + (-2 / 5) * w5_mul_1_1001 + (-6 /
    5) * w5_mul_01_001 + 2 * w5_mul_01_101 + 36 / 5 * w5_sub_001 + 8 / 5 * w5_sub_010 + (-4 / 5) *
    w5_sub_100

theorem mwordInf_c01011 : mwordInf [0, 1, 0, 1, 1] = 3 / 2 * zeta5 + 1 / 2 * (π ^ 2 * zeta3) := by
  linear_combination 6 / 5 * w5_mul_1_1011 + 1 / 5 * w5_mul_1_1101 + (-3 / 5) * w5_mul_01_011 + 18
    / 5 * w5_sub_011 + 14 / 5 * w5_sub_101 + 3 / 5 * w5_sub_110

theorem mwordInf_c01100 : mwordInf [0, 1, 1, 0, 0] = 1 * zeta5 + -1 / 6 * (π ^ 2 * zeta3) := by
  linear_combination 1 / 2 * w5_mul_0_0110 + 1 / 2 * w5_mul_1_0101 + 1 / 10 * w5_mul_1_1001 + 3 /
    10 * w5_mul_01_001 + (-1 / 4) * w5_mul_01_010 + (-1 / 2) * w5_mul_01_101 + (-9 / 5) *
    w5_sub_001 + (-2 / 5) * w5_sub_010 + 1 / 5 * w5_sub_100

theorem mwordInf_c01101 : mwordInf [0, 1, 1, 0, 1] = 3 / 2 * zeta5 + -1 / 3 * (π ^ 2 * zeta3) := by
  linear_combination (-4 / 5) * w5_mul_1_1011 + 1 / 5 * w5_mul_1_1101 + 2 / 5 * w5_mul_01_011 +
    (-12 / 5) * w5_sub_011 + (-6 / 5) * w5_sub_101 + 3 / 5 * w5_sub_110

theorem mwordInf_c01110 : mwordInf [0, 1, 1, 1, 0] = -1 * zeta5 + 1 / 6 * (π ^ 2 * zeta3) := by
  linear_combination (-1 / 3) * w5_mul_0_1011 + 1 / 3 * w5_mul_1_0110 + 8 / 15 * w5_mul_1_1011 +
    (-2 / 15) * w5_mul_1_1101 + (-4 / 15) * w5_mul_01_011 + 1 / 6 * w5_mul_01_101 + 8 / 5 *
    w5_sub_011 + 4 / 5 * w5_sub_101 + (-2 / 5) * w5_sub_110

theorem mwordInf_c01111 : mwordInf [0, 1, 1, 1, 1] = 1 * zeta5 := by
  linear_combination 1 / 5 * w5_mul_1_1111 + 1 * w5_sub_111

end QED.Polylog
