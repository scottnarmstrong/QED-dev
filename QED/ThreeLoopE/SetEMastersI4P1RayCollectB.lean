/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1RayAtomsA
public import QED.ThreeLoopE.SetEMastersI4P1RayAtomsB
public import QED.ThreeLoopE.SetEMastersI4P1RayAtomsC
public import QED.ThreeLoopE.SetEMastersI4P1RayAtomsD
import QED.ThreeLoopE.SetEMastersI4P1RayShuffle

/-!
# Set (e), master I₄: collection of the mapped linear ray numerator
-/

@[expose] public section

open Set Real QED.Polylog QED.Polylog.HPL

namespace QED.ThreeLoopE

/-- Terms 33 through 40 in the numerator of the mapped ray. -/
noncomputable def i4P1RayNumerator04 (x : ℝ) : ℝ :=
  (-9 * x ^ 3 + 45 * x ^ 2 - 36 * x) * (i4RealDilog ((x - 1) / x))
    + (36 * x ^ 2 - 36 * x) * ((i4RealDilog ((x - 1) / x)) * (log (-(x - 1) / (x + 1))))
    + (12 * x) * ((i4RealDilog ((x - 1) / x)) * (log (1 / (x + 1))))
    + (-30 * x ^ 2 + 30 * x) * ((i4RealDilog ((x - 1) / x)) * (log (x / (x + 1))))
    + (36 * x ^ 2 - 45 * x + 9) * (i4RealDilog (1 - x))
    + (48 * x ^ 2 - 48 * x) * ((i4RealDilog (1 - x)) * (log (-(x - 1) / (x + 1))))
    + (-6 * x ^ 2 - 18 * x) * ((i4RealDilog (1 - x)) * (log (1 / (x + 1))))
    + (-12 * x ^ 2) * ((i4RealDilog (1 - x)) * (log (x / (x + 1))))

theorem i4_p1_ray_numerator_04 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4P1RayNumerator04 x =
      3 * π ^ 2 * x ^ 3 / 2 - 3 * π ^ 2 * x ^ 2 / 2 - 3 * π ^ 2 * x / 2 + 3 * π ^ 2 / 2
      + (3 * π ^ 2 * x ^ 2 - 5 * π ^ 2 * x) * i4RayWord [.harmonic .zero] x
      + (9 * x ^ 3 - 45 * x ^ 2 + 36 * x) * i4RayWord [.harmonic .zero, .harmonic .zero] x
      + (90 * x ^ 2 - 90 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic
        .zero] x
      + (36 * x ^ 2 - 36 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic .one]
        x
      + (6 * x ^ 2 + 6 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic
        .negOne] x
      + (54 * x ^ 2 - 66 * x) * i4RayWord [.harmonic .zero, .harmonic .one, .harmonic .zero]
        x
      + (6 * x ^ 2 + 6 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic
        .zero] x
      + (-2 * π ^ 2 * x ^ 2 + 2 * π ^ 2 * x) * i4RayWord [.harmonic .one] x
      + (9 * x ^ 3 - 9 * x ^ 2 - 9 * x + 9) * i4RayWord [.harmonic .one, .harmonic .zero] x
      + (72 * x ^ 2 - 96 * x) * i4RayWord [.harmonic .one, .harmonic .zero, .harmonic .zero]
        x
      + (-12 * x ^ 2 + 12 * x) * i4RayWord [.harmonic .one, .harmonic .zero, .harmonic .one]
        x
      + (-24 * x ^ 2 + 72 * x) * i4RayWord [.harmonic .one, .harmonic .zero, .harmonic
        .negOne] x
      + (-24 * x ^ 2 + 24 * x) * i4RayWord [.harmonic .one, .harmonic .one, .harmonic .zero]
        x
      + (-24 * x ^ 2 + 72 * x) * i4RayWord [.harmonic .one, .harmonic .negOne, .harmonic
        .zero] x
      + (-4 * π ^ 2 * x ^ 2 + 12 * π ^ 2 * x) * i4RayWord [.harmonic .negOne] x
      + (6 * x ^ 2 + 6 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic
        .zero] x
      + (-24 * x ^ 2 + 72 * x) * i4RayWord [.harmonic .negOne, .harmonic .one, .harmonic
        .zero] x := by
  simp only [i4P1RayNumerator04, i4_p1_ray_d_08 hx, i4_p1_ray_d_21 hx, i4_p1_ray_l_01 hx,
    i4_p1_ray_l_02 hx, i4_p1_ray_l_03 hx]
  linear_combination
    (18 * x ^ 2 - 30 * x) * i4_p1_ray_shuffle_0_10 hx
    + (30 * x ^ 2 - 30 * x) * i4_p1_ray_shuffle_00_0 hx
    + (36 * x ^ 2 - 36 * x) * i4_p1_ray_shuffle_00_1 hx
    + (6 * x ^ 2 + 6 * x) * i4_p1_ray_shuffle_00_N hx
    + (-12 * x ^ 2 + 12 * x) * i4_p1_ray_shuffle_10_1 hx
    + (-24 * x ^ 2 + 72 * x) * i4_p1_ray_shuffle_10_N hx

/-- Terms 41 through 48 in the numerator of the mapped ray. -/
noncomputable def i4P1RayNumerator05 (x : ℝ) : ℝ :=
  (-24 * x ^ 2 + 24 * x) * ((i4RealDilog ((x - 1) * (x + 1) / x ^ 2)) * (log (-(x - 1) / (x
        + 1))))
    + (-30 * x ^ 2 + 30 * x) * ((i4RealDilog ((x - 1) * (x + 1) / x ^ 2)) * (log (1 / (x +
        1))))
    + (-12 * x ^ 2 + 24 * x) * ((i4RealDilog ((x - 1) * (x + 1) / x ^ 2)) * (log (x / (x +
        1))))
    + (9 * x - 9) * (i4RealDilog (x / (x + 1)))
    + (30 * x ^ 2 - 12 * x) * ((i4RealDilog (x / (x + 1))) * (log (1 / (x + 1))))
    + (-126 * x ^ 2 + 54 * x) * ((i4RealDilog (x / (x + 1))) * (log (x / (x + 1))))
    + (9 * x ^ 3 + 9 * x ^ 2 - 9 * x - 9) * (i4RealDilog ((x ^ 2 + x + 1) / (x + 1) ^ 2))
    + (12 * x) * ((i4RealDilog ((x ^ 2 + x + 1) / (x + 1) ^ 2)) * (log (1 / (x + 1))))

theorem i4_p1_ray_numerator_05 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4P1RayNumerator05 x =
      3 * π ^ 2 * x ^ 3 / 2 + 3 * π ^ 2 * x ^ 2 / 2 - 3 * π ^ 2 * x / 2 - 3 * π ^ 2 / 2
      + (2 * π ^ 2 * x ^ 2 - 4 * π ^ 2 * x) * i4RayWord [.harmonic .zero] x
      + (144 * x ^ 2 - 288 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic
        .zero] x
      + (-96 * x ^ 2 + 96 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic
        .one] x
      + (-516 * x ^ 2 + 420 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic
        .negOne] x
      + (-72 * x ^ 2 + 48 * x) * i4RayWord [.harmonic .zero, .harmonic .one, .harmonic
        .zero] x
      + (9 * x - 9) * i4RayWord [.harmonic .zero, .harmonic .negOne] x
      + (-414 * x ^ 2 + 414 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic
        .zero] x
      + (318 * x ^ 2 - 138 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic
        .negOne] x
      + (-4 * π ^ 2 * x ^ 2 + 4 * π ^ 2 * x) * i4RayWord [.harmonic .one] x
      + (-48 * x ^ 2) * i4RayWord [.harmonic .one, .harmonic .zero, .harmonic .zero] x
      + (-48 * x ^ 2 + 48 * x) * i4RayWord [.harmonic .one, .harmonic .zero, .harmonic .one]
        x
      + (-132 * x ^ 2 + 156 * x) * i4RayWord [.harmonic .one, .harmonic .zero, .harmonic
        .negOne] x
      + (-96 * x ^ 2 + 96 * x) * i4RayWord [.harmonic .one, .harmonic .one, .harmonic .zero]
        x
      + (-84 * x ^ 2 + 108 * x) * i4RayWord [.harmonic .one, .harmonic .negOne, .harmonic
        .zero] x
      + (-11 * π ^ 2 * x ^ 2 + 11 * π ^ 2 * x) * i4RayWord [.harmonic .negOne] x
      + (18 * x ^ 3 + 18 * x ^ 2 - 18 * x - 18) * i4RayWord [.harmonic .negOne, .harmonic
        .zero] x
      + (-312 * x ^ 2 + 408 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic
        .zero] x
      + (48 * x ^ 2 - 48 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic
        .one] x
      + (354 * x ^ 2 - 276 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic
        .negOne] x
      + (-84 * x ^ 2 + 108 * x) * i4RayWord [.harmonic .negOne, .harmonic .one, .harmonic
        .zero] x
      + (-36 * x ^ 3 - 36 * x ^ 2 + 27 * x + 45) * i4RayWord [.harmonic .negOne, .harmonic
        .negOne] x
      + (390 * x ^ 2 - 414 * x) * i4RayWord [.harmonic .negOne, .harmonic .negOne, .harmonic
        .zero] x
      + (-288 * x ^ 2 + 270 * x) * i4RayWord [.harmonic .negOne, .harmonic .negOne,
        .harmonic .negOne] x
      + (12 * x) * i4RayWord [.harmonic .negOne, .quadratic, .harmonic .zero] x
      + (-24 * x) * i4RayWord [.harmonic .negOne, .quadratic, .harmonic .negOne] x
      + (-9 * x ^ 3 - 9 * x ^ 2 + 9 * x + 9) * i4RayWord [.quadratic, .harmonic .zero] x
      + (12 * x) * i4RayWord [.quadratic, .harmonic .zero, .harmonic .negOne] x
      + (18 * x ^ 3 + 18 * x ^ 2 - 18 * x - 18) * i4RayWord [.quadratic, .harmonic .negOne]
        x
      + (12 * x) * i4RayWord [.quadratic, .harmonic .negOne, .harmonic .zero] x
      + (-48 * x) * i4RayWord [.quadratic, .harmonic .negOne, .harmonic .negOne] x := by
  simp only [i4P1RayNumerator05, i4_p1_ray_d_07 hx, i4_p1_ray_d_09 hx, i4_p1_ray_d_33 hx,
    i4_p1_ray_l_01 hx, i4_p1_ray_l_02 hx, i4_p1_ray_l_03 hx]
  linear_combination
    (24 * x ^ 2 - 48 * x) * i4_p1_ray_shuffle_0_10 hx
    + (-24 * x ^ 2 + 48 * x) * i4_p1_ray_shuffle_0_N0 hx
    + (126 * x ^ 2 - 54 * x) * i4_p1_ray_shuffle_0_NN hx
    + (48 * x ^ 2 - 96 * x) * i4_p1_ray_shuffle_00_0 hx
    + (-96 * x ^ 2 + 96 * x) * i4_p1_ray_shuffle_00_1 hx
    + (-264 * x ^ 2 + 312 * x) * i4_p1_ray_shuffle_00_N hx
    + (-126 * x ^ 2 + 54 * x) * i4_p1_ray_shuffle_0N_0 hx
    + (96 * x ^ 2 - 42 * x) * i4_p1_ray_shuffle_0N_N hx
    + (48 * x ^ 2 - 48 * x) * i4_p1_ray_shuffle_1_N0 hx
    + (-48 * x ^ 2 + 48 * x) * i4_p1_ray_shuffle_10_1 hx
    + (-132 * x ^ 2 + 156 * x) * i4_p1_ray_shuffle_10_N hx
    + (12 * x) * i4_p1_ray_shuffle_N_Q0 hx
    + (-24 * x) * i4_p1_ray_shuffle_N_QN hx
    + (132 * x ^ 2 - 180 * x) * i4_p1_ray_shuffle_N0_N hx
    + (-96 * x ^ 2 + 90 * x) * i4_p1_ray_shuffle_NN_N hx

/-- Terms 49 through 56 in the numerator of the mapped ray. -/
noncomputable def i4P1RayNumerator06 (x : ℝ) : ℝ :=
  (-12 * x ^ 2) * ((i4RealDilog ((x ^ 2 + x + 1) / (x + 1) ^ 2)) * (log (x / (x + 1))))
    + (30 * x ^ 2 - 30 * x) * ((i4RealDilog ((x ^ 2 + x + 1) / (x + 1) ^ 2)) * (log ((x ^ 2
        + x + 1) / (x + 1) ^ 2)))
    + (9 - 9 * x) * (i4RealDilog (x ^ 2 / ((x - 1) * (x + 1))))
    + (24 * x ^ 2) * ((i4RealDilog (x ^ 2 / ((x - 1) * (x + 1)))) * (log (x / (x + 1))))
    + (18 * x) * ((i4RealDilog (-x ^ 2 / (x + 1))) * (log (1 / (x + 1))))
    + (-48 * x ^ 2) * ((i4RealDilog (-x ^ 2 / (x + 1))) * (log (x / (x + 1))))
    + (30 * x ^ 2) * ((i4RealDilog (x ^ 2 + x + 1)) * (log (1 / (x + 1))))
    + (30 * x ^ 2) * ((i4RealDilog (x ^ 2 + x + 1)) * (log (x / (x + 1))))

theorem i4_p1_ray_numerator_06 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4P1RayNumerator06 x =
      (3 * π ^ 2 * x ^ 2) * i4RayWord [.harmonic .zero] x
      + (-96 * x ^ 2) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic .one] x
      + (-96 * x ^ 2) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic .negOne] x
      + (192 * x ^ 2) * i4RayWord [.harmonic .zero, .harmonic .zero, .quadratic] x
      + (18 * x - 18) * i4RayWord [.harmonic .zero, .harmonic .one] x
      + (-48 * x ^ 2) * i4RayWord [.harmonic .zero, .harmonic .one, .harmonic .zero] x
      + (-24 * x ^ 2) * i4RayWord [.harmonic .zero, .harmonic .one, .harmonic .one] x
      + (72 * x ^ 2) * i4RayWord [.harmonic .zero, .harmonic .one, .harmonic .negOne] x
      + (18 - 18 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne] x
      + (-72 * x ^ 2) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic .zero] x
      + (72 * x ^ 2) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic .one] x
      + (168 * x ^ 2 - 72 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic
        .negOne] x
      + (-144 * x ^ 2 + 36 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .quadratic]
        x
      + (78 * x ^ 2) * i4RayWord [.harmonic .zero, .quadratic, .harmonic .zero] x
      + (-150 * x ^ 2 + 36 * x) * i4RayWord [.harmonic .zero, .quadratic, .harmonic .negOne]
        x
      + (-24 * x ^ 2) * i4RayWord [.harmonic .one, .harmonic .zero, .harmonic .one] x
      + (24 * x ^ 2) * i4RayWord [.harmonic .one, .harmonic .zero, .harmonic .negOne] x
      + (9 * x - 9) * i4RayWord [.harmonic .one, .harmonic .one] x
      + (-24 * x ^ 2) * i4RayWord [.harmonic .one, .harmonic .one, .harmonic .zero] x
      + (24 * x ^ 2) * i4RayWord [.harmonic .one, .harmonic .one, .harmonic .negOne] x
      + (9 - 9 * x) * i4RayWord [.harmonic .one, .harmonic .negOne] x
      + (24 * x ^ 2) * i4RayWord [.harmonic .one, .harmonic .negOne, .harmonic .zero] x
      + (24 * x ^ 2) * i4RayWord [.harmonic .one, .harmonic .negOne, .harmonic .one] x
      + (-48 * x ^ 2) * i4RayWord [.harmonic .one, .harmonic .negOne, .harmonic .negOne] x
      + (-18 * π ^ 2 * x ^ 2 + 10 * π ^ 2 * x) * i4RayWord [.harmonic .negOne] x
      + (-48 * x ^ 2) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic .zero] x
      + (72 * x ^ 2) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic .one] x
      + (24 * x ^ 2 + 84 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic
        .negOne] x
      + (-84 * x ^ 2 - 24 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .quadratic]
        x
      + (9 - 9 * x) * i4RayWord [.harmonic .negOne, .harmonic .one] x
      + (24 * x ^ 2) * i4RayWord [.harmonic .negOne, .harmonic .one, .harmonic .zero] x
      + (24 * x ^ 2) * i4RayWord [.harmonic .negOne, .harmonic .one, .harmonic .one] x
      + (-48 * x ^ 2) * i4RayWord [.harmonic .negOne, .harmonic .one, .harmonic .negOne] x
      + (9 * x - 9) * i4RayWord [.harmonic .negOne, .harmonic .negOne] x
      + (-120 * x ^ 2 + 240 * x) * i4RayWord [.harmonic .negOne, .harmonic .negOne,
        .harmonic .zero] x
      + (-48 * x ^ 2) * i4RayWord [.harmonic .negOne, .harmonic .negOne, .harmonic .one] x
      + (504 * x ^ 2 - 666 * x) * i4RayWord [.harmonic .negOne, .harmonic .negOne, .harmonic
        .negOne] x
      + (-24 * x ^ 2 + 84 * x) * i4RayWord [.harmonic .negOne, .harmonic .negOne,
        .quadratic] x
      + (120 * x ^ 2 - 120 * x) * i4RayWord [.harmonic .negOne, .quadratic, .harmonic .zero]
        x
      + (-108 * x ^ 2 + 222 * x) * i4RayWord [.harmonic .negOne, .quadratic, .harmonic
        .negOne] x
      + (5 * π ^ 2 * x ^ 2 - 5 * π ^ 2 * x) * i4RayWord [.quadratic] x
      + (-36 * x ^ 2) * i4RayWord [.quadratic, .harmonic .zero, .harmonic .zero] x
      + (54 * x ^ 2 - 60 * x) * i4RayWord [.quadratic, .harmonic .zero, .harmonic .negOne] x
      + (-30 * x ^ 2 + 30 * x) * i4RayWord [.quadratic, .harmonic .zero, .quadratic] x
      + (114 * x ^ 2 - 120 * x) * i4RayWord [.quadratic, .harmonic .negOne, .harmonic .zero]
        x
      + (-192 * x ^ 2 + 360 * x) * i4RayWord [.quadratic, .harmonic .negOne, .harmonic
        .negOne] x
      + (60 * x ^ 2 - 60 * x) * i4RayWord [.quadratic, .harmonic .negOne, .quadratic] x
      + (-60 * x ^ 2 + 60 * x) * i4RayWord [.quadratic, .quadratic, .harmonic .zero] x
      + (120 * x ^ 2 - 120 * x) * i4RayWord [.quadratic, .quadratic, .harmonic .negOne] x := by
  simp only [i4P1RayNumerator06, i4_p1_ray_d_09 hx, i4_p1_ray_d_20 hx, i4_p1_ray_d_30 hx,
    i4_p1_ray_d_31 hx, i4_p1_ray_l_00 hx, i4_p1_ray_l_02 hx, i4_p1_ray_l_03 hx]
  linear_combination
    (-24 * x ^ 2) * i4_p1_ray_shuffle_0_11 hx
    + (24 * x ^ 2) * i4_p1_ray_shuffle_0_1N hx
    + (-24 * x ^ 2) * i4_p1_ray_shuffle_0_N0 hx
    + (24 * x ^ 2) * i4_p1_ray_shuffle_0_N1 hx
    + (72 * x ^ 2) * i4_p1_ray_shuffle_0_NN hx
    + (-48 * x ^ 2) * i4_p1_ray_shuffle_0_NQ hx
    + (-18 * x ^ 2) * i4_p1_ray_shuffle_0_Q0 hx
    + (-54 * x ^ 2) * i4_p1_ray_shuffle_0_QN hx
    + (-48 * x ^ 2) * i4_p1_ray_shuffle_01_0 hx
    + (48 * x ^ 2) * i4_p1_ray_shuffle_01_N hx
    + (-48 * x ^ 2) * i4_p1_ray_shuffle_0N_0 hx
    + (48 * x ^ 2 - 36 * x) * i4_p1_ray_shuffle_0N_N hx
    + (96 * x ^ 2) * i4_p1_ray_shuffle_0Q_0 hx
    + (-96 * x ^ 2 + 36 * x) * i4_p1_ray_shuffle_0Q_N hx
    + (24 * x ^ 2) * i4_p1_ray_shuffle_11_N hx
    + (-24 * x ^ 2) * i4_p1_ray_shuffle_1N_N hx
    + (108 * x ^ 2 - 60 * x) * i4_p1_ray_shuffle_N_Q0 hx
    + (-36 * x ^ 2 + 120 * x) * i4_p1_ray_shuffle_N_QN hx
    + (-96 * x ^ 2 + 120 * x) * i4_p1_ray_shuffle_N0_N hx
    + (60 * x ^ 2 - 60 * x) * i4_p1_ray_shuffle_N0_Q hx
    + (-24 * x ^ 2) * i4_p1_ray_shuffle_N1_N hx
    + (168 * x ^ 2 - 222 * x) * i4_p1_ray_shuffle_NN_N hx
    + (-120 * x ^ 2 + 120 * x) * i4_p1_ray_shuffle_NN_Q hx
    + (48 * x ^ 2 - 18 * x) * i4_p1_ray_shuffle_NQ_N hx
    + (-30 * x ^ 2 + 30 * x) * i4_p1_ray_shuffle_Q0_Q hx
    + (60 * x ^ 2 - 60 * x) * i4_p1_ray_shuffle_QN_Q hx

/-- Terms 57 through 64 in the numerator of the mapped ray. -/
noncomputable def i4P1RayNumerator07 (x : ℝ) : ℝ :=
  (24 * x ^ 2 - 24 * x) * ((i4RealDilog (x ^ 2)) * (log (1 / (x + 1))))
    + (-84 * x ^ 2 + 84 * x) * ((i4RealDilog (x ^ 2)) * (log (x / (x + 1))))
    + (30 * x) * ((i4RealDilog (1 / (x ^ 2 + x + 1))) * (log (1 / (x + 1))))
    + (-30 * x ^ 2 - 30 * x) * ((i4RealDilog (1 / (x ^ 2 + x + 1))) * (log ((x ^ 2 + x + 1)
        / (x + 1) ^ 2)))
    + (-30 * x ^ 2) * ((i4RealDilog (x ^ 2 / (x ^ 2 + x + 1))) * (log (x / (x + 1))))
    + (30 * x ^ 2 + 30 * x) * ((i4RealDilog (x ^ 2 / (x ^ 2 + x + 1))) * (log ((x ^ 2 + x +
        1) / (x + 1) ^ 2)))
    + (9 * x ^ 3 + 9 * x ^ 2 - 9 * x - 9) * (i4RealDilog (-(x ^ 2 + x + 1) / x))
    + (-18 * x) * ((i4RealDilog (-(x ^ 2 + x + 1) / x)) * (log (1 / (x + 1))))

theorem i4_p1_ray_numerator_07 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4P1RayNumerator07 x =
      -3 * π ^ 2 * x ^ 3 / 2 - 3 * π ^ 2 * x ^ 2 / 2 + 3 * π ^ 2 * x / 2 + 3 * π ^ 2 / 2
      + (-9 * x ^ 3 - 9 * x ^ 2 + 9 * x + 9) * i4RayWord [.harmonic .zero, .harmonic .zero]
        x
      + (-336 * x ^ 2 + 336 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic
        .one] x
      + (456 * x ^ 2 - 354 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic
        .negOne] x
      + (-120 * x ^ 2) * i4RayWord [.harmonic .zero, .harmonic .zero, .quadratic] x
      + (-168 * x ^ 2 + 168 * x) * i4RayWord [.harmonic .zero, .harmonic .one, .harmonic
        .zero] x
      + (120 * x ^ 2 - 120 * x) * i4RayWord [.harmonic .zero, .harmonic .one, .harmonic
        .negOne] x
      + (18 * x ^ 3 + 18 * x ^ 2 - 18 * x - 18) * i4RayWord [.harmonic .zero, .harmonic
        .negOne] x
      + (228 * x ^ 2 - 186 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic
        .zero] x
      + (120 * x ^ 2 - 120 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic
        .one] x
      + (-120 * x ^ 2 + 552 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic
        .negOne] x
      + (-120 * x ^ 2 - 180 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne,
        .quadratic] x
      + (-60 * x ^ 2) * i4RayWord [.harmonic .zero, .quadratic, .harmonic .zero] x
      + (-150 * x ^ 2 - 180 * x) * i4RayWord [.harmonic .zero, .quadratic, .harmonic
        .negOne] x
      + (150 * x ^ 2 + 120 * x) * i4RayWord [.harmonic .zero, .quadratic, .quadratic] x
      + (10 * π ^ 2 * x ^ 2 + 2 * π ^ 2 * x) * i4RayWord [.harmonic .negOne] x
      + (-18 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic .zero] x
      + (120 * x ^ 2 - 120 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic
        .one] x
      + (-60 * x ^ 2 + 276 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic
        .negOne] x
      + (-60 * x ^ 2 - 120 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .quadratic]
        x
      + (60 * x ^ 2 + 48 * x) * i4RayWord [.harmonic .negOne, .quadratic, .harmonic .zero] x
      + (30 * x ^ 2 - 66 * x) * i4RayWord [.harmonic .negOne, .quadratic, .harmonic .negOne]
        x
      + (-30 * x ^ 2 + 30 * x) * i4RayWord [.harmonic .negOne, .quadratic, .quadratic] x
      + (-5 * π ^ 2 * x ^ 2 - 5 * π ^ 2 * x) * i4RayWord [.quadratic] x
      + (9 * x ^ 3 + 9 * x ^ 2 - 9 * x - 9) * i4RayWord [.quadratic, .harmonic .zero] x
      + (-30 * x ^ 2 - 12 * x) * i4RayWord [.quadratic, .harmonic .zero, .harmonic .negOne]
        x
      + (60 * x ^ 2 + 30 * x) * i4RayWord [.quadratic, .harmonic .zero, .quadratic] x
      + (-18 * x ^ 3 - 18 * x ^ 2 + 18 * x + 18) * i4RayWord [.quadratic, .harmonic .negOne]
        x
      + (30 * x ^ 2 + 48 * x) * i4RayWord [.quadratic, .harmonic .negOne, .harmonic .zero] x
      + (60 * x ^ 2 - 132 * x) * i4RayWord [.quadratic, .harmonic .negOne, .harmonic
        .negOne] x
      + (-30 * x ^ 2 + 30 * x) * i4RayWord [.quadratic, .harmonic .negOne, .quadratic] x
      + (-30 * x ^ 2 - 60 * x) * i4RayWord [.quadratic, .quadratic, .harmonic .zero] x
      + (-30 * x ^ 2 + 30 * x) * i4RayWord [.quadratic, .quadratic, .harmonic .negOne] x := by
  simp only [i4P1RayNumerator07, i4_p1_ray_d_13 hx, i4_p1_ray_d_23 hx, i4_p1_ray_d_29 hx,
    i4_p1_ray_d_32 hx, i4_p1_ray_l_00 hx, i4_p1_ray_l_02 hx, i4_p1_ray_l_03 hx]
  linear_combination
    (-30 * x ^ 2) * i4_p1_ray_shuffle_0_QN hx
    + (30 * x ^ 2) * i4_p1_ray_shuffle_0_QQ hx
    + (-18 * x) * i4_p1_ray_shuffle_00_N hx
    + (-168 * x ^ 2 + 168 * x) * i4_p1_ray_shuffle_01_0 hx
    + (120 * x ^ 2 - 120 * x) * i4_p1_ray_shuffle_01_N hx
    + (228 * x ^ 2 - 168 * x) * i4_p1_ray_shuffle_0N_0 hx
    + (-60 * x ^ 2 + 276 * x) * i4_p1_ray_shuffle_0N_N hx
    + (-60 * x ^ 2 - 60 * x) * i4_p1_ray_shuffle_0N_Q hx
    + (-60 * x ^ 2) * i4_p1_ray_shuffle_0Q_0 hx
    + (-60 * x ^ 2 - 120 * x) * i4_p1_ray_shuffle_0Q_N hx
    + (60 * x ^ 2 + 60 * x) * i4_p1_ray_shuffle_0Q_Q hx
    + (60 * x ^ 2 + 48 * x) * i4_p1_ray_shuffle_N_Q0 hx
    + (30 * x ^ 2 - 66 * x) * i4_p1_ray_shuffle_N_QN hx
    + (-30 * x ^ 2 + 30 * x) * i4_p1_ray_shuffle_N_QQ hx
    + (-30 * x ^ 2 - 30 * x) * i4_p1_ray_shuffle_Q0_Q hx

end QED.ThreeLoopE

end
