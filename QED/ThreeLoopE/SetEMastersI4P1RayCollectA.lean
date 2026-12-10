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

/-- Terms 1 through 8 in the numerator of the mapped ray. -/
noncomputable def i4P1RayNumerator00 (x : ℝ) : ℝ :=
  (-6 * x ^ 2 + 6 * x) * ((i4RealDilog (1 / (x))) * (log (1 / (x + 1))))
    + (-6 * x ^ 2 + 6 * x) * ((i4RealDilog (1 / (x))) * (log (x / (x + 1))))
    + (6 * x ^ 2 - 30 * x) * ((i4RealDilog (x + 1)) * (log (1 / (x + 1))))
    + (6 * x ^ 2 - 30 * x) * ((i4RealDilog (x + 1)) * (log (x / (x + 1))))
    + (6 * x) * ((i4RealDilog ((x + 1) ^ 2 / x)) * (log (1 / (x + 1))))
    + (-6 * x ^ 2) * ((i4RealDilog ((x + 1) ^ 2 / x)) * (log (x / (x + 1))))
    + (-24 * x ^ 2 + 24 * x) * ((i4RealDilog (-(x - 1) * (x + 1))) * (log (-(x - 1) / (x +
        1))))
    + (-24 * x ^ 2 + 36 * x) * ((i4RealDilog (-(x - 1) * (x + 1))) * (log (1 / (x + 1))))

theorem i4_p1_ray_numerator_00 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4P1RayNumerator00 x =
      (-3 * π ^ 2 * x ^ 2 - 3 * π ^ 2 * x) * i4RayWord [.harmonic .zero] x
      + (36 * x ^ 2 - 18 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic
        .zero] x
      + (12 * x ^ 2 - 12 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic .one]
        x
      + (-18 * x ^ 2 + 18 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic
        .negOne] x
      + (-12 * x ^ 2) * i4RayWord [.harmonic .zero, .harmonic .zero, .quadratic] x
      + (6 * x ^ 2 - 6 * x) * i4RayWord [.harmonic .zero, .harmonic .one, .harmonic .zero] x
      + (-12 * x ^ 2 + 12 * x) * i4RayWord [.harmonic .zero, .harmonic .one, .harmonic
        .negOne] x
      + (-36 * x ^ 2 + 48 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic
        .zero] x
      + (-12 * x ^ 2 + 12 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic
        .one] x
      + (18 * x ^ 2 - 6 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .quadratic] x
      + (-6 * x ^ 2) * i4RayWord [.harmonic .zero, .quadratic, .harmonic .zero] x
      + (6 * x ^ 2 - 6 * x) * i4RayWord [.harmonic .zero, .quadratic, .harmonic .negOne] x
      + (4 * π ^ 2 * x ^ 2 - 4 * π ^ 2 * x) * i4RayWord [.harmonic .one] x
      + (48 * x ^ 2 - 48 * x) * i4RayWord [.harmonic .one, .harmonic .zero, .harmonic .one]
        x
      + (96 * x ^ 2 - 120 * x) * i4RayWord [.harmonic .one, .harmonic .zero, .harmonic
        .negOne] x
      + (96 * x ^ 2 - 96 * x) * i4RayWord [.harmonic .one, .harmonic .one, .harmonic .zero]
        x
      + (48 * x ^ 2 - 72 * x) * i4RayWord [.harmonic .one, .harmonic .negOne, .harmonic
        .zero] x
      + (12 * π ^ 2 * x ^ 2 - 6 * π ^ 2 * x) * i4RayWord [.harmonic .negOne] x
      + (-54 * x ^ 2 + 78 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic
        .zero] x
      + (-60 * x ^ 2 + 60 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic
        .one] x
      + (-72 * x ^ 2 + 48 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic
        .negOne] x
      + (18 * x ^ 2 - 6 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .quadratic] x
      + (48 * x ^ 2 - 72 * x) * i4RayWord [.harmonic .negOne, .harmonic .one, .harmonic
        .zero] x
      + (-144 * x ^ 2 + 96 * x) * i4RayWord [.harmonic .negOne, .harmonic .negOne, .harmonic
        .zero] x
      + (-24 * x ^ 2 + 24 * x) * i4RayWord [.harmonic .negOne, .harmonic .negOne,
        .quadratic] x
      + (12 * x ^ 2) * i4RayWord [.harmonic .negOne, .quadratic, .harmonic .zero] x
      + (-12 * x ^ 2 + 12 * x) * i4RayWord [.harmonic .negOne, .quadratic, .harmonic
        .negOne] x := by
  simp only [i4P1RayNumerator00, i4_p1_ray_d_04 hx, i4_p1_ray_d_12 hx, i4_p1_ray_d_24 hx,
    i4_p1_ray_d_26 hx, i4_p1_ray_l_01 hx, i4_p1_ray_l_02 hx, i4_p1_ray_l_03 hx]
  linear_combination
    (-18 * x ^ 2 + 30 * x) * i4_p1_ray_shuffle_0_N0 hx
    + (12 * x ^ 2) * i4_p1_ray_shuffle_0_NQ hx
    + (12 * x ^ 2 - 6 * x) * i4_p1_ray_shuffle_00_0 hx
    + (-18 * x ^ 2 + 18 * x) * i4_p1_ray_shuffle_00_N hx
    + (6 * x ^ 2 - 6 * x) * i4_p1_ray_shuffle_01_0 hx
    + (-12 * x ^ 2 + 12 * x) * i4_p1_ray_shuffle_01_N hx
    + (-6 * x ^ 2) * i4_p1_ray_shuffle_0Q_0 hx
    + (6 * x ^ 2 - 6 * x) * i4_p1_ray_shuffle_0Q_N hx
    + (-48 * x ^ 2 + 48 * x) * i4_p1_ray_shuffle_1_N0 hx
    + (48 * x ^ 2 - 48 * x) * i4_p1_ray_shuffle_10_1 hx
    + (96 * x ^ 2 - 120 * x) * i4_p1_ray_shuffle_10_N hx
    + (-72 * x ^ 2 + 48 * x) * i4_p1_ray_shuffle_N0_N hx
    + (-12 * x ^ 2 + 12 * x) * i4_p1_ray_shuffle_NQ_N hx

/-- Terms 9 through 16 in the numerator of the mapped ray. -/
noncomputable def i4P1RayNumerator01 (x : ℝ) : ℝ :=
  (-30 * x ^ 2 + 30 * x) * ((i4RealDilog (-(x - 1) * (x + 1))) * (log (x / (x + 1))))
    + (48 * x) * ((i4RealDilog (-1 / (x * (x + 1)))) * (log (1 / (x + 1))))
    + (-18 * x ^ 2) * ((i4RealDilog (-1 / (x * (x + 1)))) * (log (x / (x + 1))))
    + (-9 * x ^ 3 + 9 * x ^ 2) * (i4RealDilog (-1 / ((x - 1) * (x + 1))))
    + (-72 * x ^ 2 + 60 * x) * ((i4RealDilog (x)) * (log (1 / (x + 1))))
    + (48 * x ^ 2 - 60 * x) * ((i4RealDilog (x)) * (log (x / (x + 1))))
    + (30 * x ^ 2 - 18 * x) * ((i4RealDilog (-x * (x + 1))) * (log (1 / (x + 1))))
    + (78 * x ^ 2) * ((i4RealDilog (-x * (x + 1))) * (log (x / (x + 1))))

theorem i4_p1_ray_numerator_01 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4P1RayNumerator01 x =
      -3 * π ^ 2 * x ^ 3 / 2 + 3 * π ^ 2 * x ^ 2 / 2
      + (-2 * π ^ 2 * x ^ 2 + 5 * π ^ 2 * x) * i4RayWord [.harmonic .zero] x
      + (54 * x ^ 2) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic .zero] x
      + (96 * x ^ 2 - 120 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic
        .one] x
      + (18 * x ^ 2 + 48 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic
        .negOne] x
      + (-192 * x ^ 2) * i4RayWord [.harmonic .zero, .harmonic .zero, .quadratic] x
      + (-12 * x ^ 2) * i4RayWord [.harmonic .zero, .harmonic .one, .harmonic .zero] x
      + (24 * x ^ 2) * i4RayWord [.harmonic .zero, .harmonic .one, .harmonic .negOne] x
      + (78 * x ^ 2 - 12 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic
        .zero] x
      + (24 * x ^ 2) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic .one] x
      + (-18 * x ^ 2 + 96 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic
        .negOne] x
      + (30 * x ^ 2 - 66 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .quadratic] x
      + (-96 * x ^ 2) * i4RayWord [.harmonic .zero, .quadratic, .harmonic .zero] x
      + (126 * x ^ 2 - 66 * x) * i4RayWord [.harmonic .zero, .quadratic, .harmonic .negOne]
        x
      + (18 * x ^ 3 - 18 * x ^ 2) * i4RayWord [.harmonic .one, .harmonic .zero] x
      + (-120 * x ^ 2 + 120 * x) * i4RayWord [.harmonic .one, .harmonic .zero, .harmonic
        .zero] x
      + (60 * x ^ 2 - 60 * x) * i4RayWord [.harmonic .one, .harmonic .zero, .harmonic
        .negOne] x
      + (9 * x ^ 3 - 9 * x ^ 2) * i4RayWord [.harmonic .one, .harmonic .one] x
      + (-9 * x ^ 3 + 9 * x ^ 2) * i4RayWord [.harmonic .one, .harmonic .negOne] x
      + (60 * x ^ 2 - 60 * x) * i4RayWord [.harmonic .one, .harmonic .negOne, .harmonic
        .zero] x
      + (2 * π ^ 2 * x ^ 2 + 3 * π ^ 2 * x) * i4RayWord [.harmonic .negOne] x
      + (-18 * x ^ 3 + 18 * x ^ 2) * i4RayWord [.harmonic .negOne, .harmonic .zero] x
      + (138 * x ^ 2 - 72 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic
        .zero] x
      + (24 * x ^ 2) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic .one] x
      + (-78 * x ^ 2 + 156 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic
        .negOne] x
      + (30 * x ^ 2 - 66 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .quadratic] x
      + (-9 * x ^ 3 + 9 * x ^ 2) * i4RayWord [.harmonic .negOne, .harmonic .one] x
      + (60 * x ^ 2 - 60 * x) * i4RayWord [.harmonic .negOne, .harmonic .one, .harmonic
        .zero] x
      + (9 * x ^ 3 - 9 * x ^ 2) * i4RayWord [.harmonic .negOne, .harmonic .negOne] x
      + (-138 * x ^ 2 + 216 * x) * i4RayWord [.harmonic .negOne, .harmonic .negOne,
        .harmonic .zero] x
      + (-54 * x ^ 2 + 144 * x) * i4RayWord [.harmonic .negOne, .harmonic .negOne, .harmonic
        .negOne] x
      + (252 * x ^ 2 - 132 * x) * i4RayWord [.harmonic .negOne, .harmonic .negOne,
        .quadratic] x
      + (-96 * x ^ 2) * i4RayWord [.harmonic .negOne, .quadratic, .harmonic .zero] x
      + (126 * x ^ 2 - 66 * x) * i4RayWord [.harmonic .negOne, .quadratic, .harmonic
        .negOne] x := by
  simp only [i4P1RayNumerator01, i4_p1_ray_d_12 hx, i4_p1_ray_d_14 hx, i4_p1_ray_d_16 hx,
    i4_p1_ray_d_19 hx, i4_p1_ray_d_25 hx, i4_p1_ray_l_02 hx, i4_p1_ray_l_03 hx]
  linear_combination
    (-60 * x ^ 2 + 60 * x) * i4_p1_ray_shuffle_0_10 hx
    + (78 * x ^ 2 - 60 * x) * i4_p1_ray_shuffle_0_N0 hx
    + (18 * x ^ 2) * i4_p1_ray_shuffle_0_NN hx
    + (-96 * x ^ 2) * i4_p1_ray_shuffle_0_NQ hx
    + (18 * x ^ 2) * i4_p1_ray_shuffle_00_0 hx
    + (-18 * x ^ 2 + 48 * x) * i4_p1_ray_shuffle_00_N hx
    + (48 * x ^ 2 - 60 * x) * i4_p1_ray_shuffle_01_0 hx
    + (24 * x ^ 2) * i4_p1_ray_shuffle_01_N hx
    + (18 * x ^ 2) * i4_p1_ray_shuffle_0N_0 hx
    + (-18 * x ^ 2 + 48 * x) * i4_p1_ray_shuffle_0N_N hx
    + (-96 * x ^ 2) * i4_p1_ray_shuffle_0Q_0 hx
    + (126 * x ^ 2 - 66 * x) * i4_p1_ray_shuffle_0Q_N hx
    + (60 * x ^ 2 - 60 * x) * i4_p1_ray_shuffle_10_N hx
    + (-78 * x ^ 2 + 108 * x) * i4_p1_ray_shuffle_N0_N hx
    + (-18 * x ^ 2 + 48 * x) * i4_p1_ray_shuffle_NN_N hx
    + (126 * x ^ 2 - 66 * x) * i4_p1_ray_shuffle_NQ_N hx

/-- Terms 17 through 24 in the numerator of the mapped ray. -/
noncomputable def i4P1RayNumerator02 (x : ℝ) : ℝ :=
  (-30 * x) * ((i4RealDilog ((x + 1) / (x ^ 2 + x + 1))) * (log (1 / (x + 1))))
    + (30 * x ^ 2 + 30 * x) * ((i4RealDilog ((x + 1) / (x ^ 2 + x + 1))) * (log ((x ^ 2 + x
        + 1) / (x + 1) ^ 2)))
    + (-30 * x) * ((i4RealDilog ((x ^ 2 + x + 1) / x ^ 2)) * (log (1 / (x + 1))))
    + (-30 * x) * ((i4RealDilog ((x ^ 2 + x + 1) / x ^ 2)) * (log (x / (x + 1))))
    + (-18 * x ^ 2 + 45 * x + 9) * (i4RealDilog (-1 / x))
    + (-6 * x ^ 2 + 72 * x) * ((i4RealDilog (-1 / x)) * (log (1 / (x + 1))))
    + (30 * x ^ 2 + 30 * x) * ((i4RealDilog (-1 / x)) * (log (x / (x + 1))))
    + (-30 * x ^ 2 + 30 * x) * ((i4RealDilog (1 / (x ^ 2))) * (log (1 / (x + 1))))

theorem i4_p1_ray_numerator_02 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4P1RayNumerator02 x =
      3 * π ^ 2 * x ^ 2 - 15 * π ^ 2 * x / 2 - 3 * π ^ 2 / 2
      + (-5 * π ^ 2 * x ^ 2 - 15 * π ^ 2 * x) * i4RayWord [.harmonic .zero] x
      + (18 * x ^ 2 - 45 * x - 9) * i4RayWord [.harmonic .zero, .harmonic .zero] x
      + (-90 * x ^ 2 + 270 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic
        .zero] x
      + (-36 * x ^ 2 - 78 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic
        .negOne] x
      + (-60 * x ^ 2 + 60 * x) * i4RayWord [.harmonic .zero, .harmonic .one, .harmonic
        .negOne] x
      + (-18 * x ^ 2 + 45 * x + 9) * i4RayWord [.harmonic .zero, .harmonic .negOne] x
      + (-66 * x ^ 2 - 48 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic
        .zero] x
      + (-60 * x ^ 2 + 60 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic
        .one] x
      + (72 * x ^ 2 - 84 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic
        .negOne] x
      + (-60 * x) * i4RayWord [.harmonic .zero, .quadratic, .harmonic .zero] x
      + (30 * x) * i4RayWord [.harmonic .zero, .quadratic, .harmonic .negOne] x
      + (4 * π ^ 2 * x ^ 2 + 22 * π ^ 2 * x) * i4RayWord [.harmonic .negOne] x
      + (-96 * x ^ 2 - 18 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic
        .zero] x
      + (-60 * x ^ 2 + 60 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic
        .one] x
      + (156 * x ^ 2 + 18 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic
        .negOne] x
      + (-60 * x ^ 2 - 60 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .quadratic]
        x
      + (240 * x ^ 2 + 120 * x) * i4RayWord [.harmonic .negOne, .harmonic .negOne, .harmonic
        .zero] x
      + (-120 * x ^ 2 - 60 * x) * i4RayWord [.harmonic .negOne, .harmonic .negOne,
        .quadratic] x
      + (-180 * x ^ 2) * i4RayWord [.harmonic .negOne, .quadratic, .harmonic .zero] x
      + (-60 * x ^ 2 - 90 * x) * i4RayWord [.harmonic .negOne, .quadratic, .harmonic
        .negOne] x
      + (120 * x ^ 2 + 90 * x) * i4RayWord [.harmonic .negOne, .quadratic, .quadratic] x
      + (5 * π ^ 2 * x ^ 2 + 5 * π ^ 2 * x) * i4RayWord [.quadratic] x
      + (-120 * x) * i4RayWord [.quadratic, .harmonic .zero, .harmonic .zero] x
      + (-120 * x ^ 2 + 90 * x) * i4RayWord [.quadratic, .harmonic .zero, .harmonic .negOne]
        x
      + (60 * x ^ 2 + 60 * x) * i4RayWord [.quadratic, .harmonic .zero, .quadratic] x
      + (-180 * x ^ 2 + 30 * x) * i4RayWord [.quadratic, .harmonic .negOne, .harmonic .zero]
        x
      + (-120 * x) * i4RayWord [.quadratic, .harmonic .negOne, .harmonic .negOne] x
      + (90 * x ^ 2 + 60 * x) * i4RayWord [.quadratic, .harmonic .negOne, .quadratic] x
      + (120 * x ^ 2 + 120 * x) * i4RayWord [.quadratic, .quadratic, .harmonic .zero] x
      + (60 * x ^ 2 + 30 * x) * i4RayWord [.quadratic, .quadratic, .harmonic .negOne] x
      + (-90 * x ^ 2 - 90 * x) * i4RayWord [.quadratic, .quadratic, .quadratic] x := by
  simp only [i4P1RayNumerator02, i4_p1_ray_d_05 hx, i4_p1_ray_d_10 hx, i4_p1_ray_d_17 hx,
    i4_p1_ray_d_28 hx, i4_p1_ray_l_00 hx, i4_p1_ray_l_02 hx, i4_p1_ray_l_03 hx]
  linear_combination
    (-60 * x) * i4_p1_ray_shuffle_0_Q0 hx
    + (30 * x) * i4_p1_ray_shuffle_0_QN hx
    + (-30 * x ^ 2 + 90 * x) * i4_p1_ray_shuffle_00_0 hx
    + (-96 * x ^ 2 - 18 * x) * i4_p1_ray_shuffle_00_N hx
    + (-60 * x ^ 2 + 60 * x) * i4_p1_ray_shuffle_01_N hx
    + (30 * x ^ 2 - 30 * x) * i4_p1_ray_shuffle_0N_0 hx
    + (36 * x ^ 2 - 42 * x) * i4_p1_ray_shuffle_0N_N hx
    + (-120 * x ^ 2 + 60 * x) * i4_p1_ray_shuffle_N_Q0 hx
    + (-60 * x) * i4_p1_ray_shuffle_N_QN hx
    + (60 * x ^ 2 + 30 * x) * i4_p1_ray_shuffle_N_QQ hx
    + (120 * x ^ 2 + 60 * x) * i4_p1_ray_shuffle_N0_N hx
    + (-60 * x ^ 2 - 60 * x) * i4_p1_ray_shuffle_N0_Q hx
    + (-60 * x ^ 2 - 30 * x) * i4_p1_ray_shuffle_NQ_N hx
    + (30 * x ^ 2 + 30 * x) * i4_p1_ray_shuffle_NQ_Q hx
    + (60 * x ^ 2 + 60 * x) * i4_p1_ray_shuffle_Q0_Q hx
    + (-30 * x ^ 2 - 30 * x) * i4_p1_ray_shuffle_QQ_Q hx

/-- Terms 25 through 32 in the numerator of the mapped ray. -/
noncomputable def i4P1RayNumerator03 (x : ℝ) : ℝ :=
  (-30 * x ^ 2 + 30 * x) * ((i4RealDilog (1 / (x ^ 2))) * (log (x / (x + 1))))
    + (9 * x ^ 3 - 9 * x ^ 2) * (i4RealDilog (1 / (x + 1)))
    + (-54 * x ^ 2 + 126 * x) * ((i4RealDilog (1 / (x + 1))) * (log (1 / (x + 1))))
    + (12 * x ^ 2 - 30 * x) * ((i4RealDilog (1 / (x + 1))) * (log (x / (x + 1))))
    + (-78 * x) * ((i4RealDilog (-(x + 1) / x ^ 2)) * (log (1 / (x + 1))))
    + (18 * x ^ 2 - 30 * x) * ((i4RealDilog (-(x + 1) / x ^ 2)) * (log (x / (x + 1))))
    + (30 * x ^ 2 - 6 * x) * ((i4RealDilog ((x + 1) / x)) * (log (1 / (x + 1))))
    + (30 * x ^ 2 - 6 * x) * ((i4RealDilog ((x + 1) / x)) * (log (x / (x + 1))))

theorem i4_p1_ray_numerator_03 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4P1RayNumerator03 x =
      3 * π ^ 2 * x ^ 3 / 2 - 3 * π ^ 2 * x ^ 2 / 2
      + (-π ^ 2 * x ^ 2 + 8 * π ^ 2 * x) * i4RayWord [.harmonic .zero] x
      + (54 * x ^ 2 + 18 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic
        .zero] x
      + (120 * x ^ 2 - 120 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic
        .one] x
      + (-108 * x ^ 2 - 204 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic
        .negOne] x
      + (72 * x ^ 2 - 120 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .quadratic] x
      + (60 * x ^ 2 - 60 * x) * i4RayWord [.harmonic .zero, .harmonic .one, .harmonic .zero]
        x
      + (-60 * x ^ 2 + 60 * x) * i4RayWord [.harmonic .zero, .harmonic .one, .harmonic
        .negOne] x
      + (30 * x ^ 2 - 360 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic
        .zero] x
      + (-60 * x ^ 2 + 60 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic
        .one] x
      + (108 * x ^ 2 - 90 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic
        .negOne] x
      + (-54 * x ^ 2 + 246 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .quadratic]
        x
      + (36 * x ^ 2 - 60 * x) * i4RayWord [.harmonic .zero, .quadratic, .harmonic .zero] x
      + (-36 * x ^ 2 + 216 * x) * i4RayWord [.harmonic .zero, .quadratic, .harmonic .negOne]
        x
      + (-40 * π ^ 2 * x) * i4RayWord [.harmonic .negOne] x
      + (9 * x ^ 3 - 9 * x ^ 2) * i4RayWord [.harmonic .negOne, .harmonic .zero] x
      + (168 * x ^ 2 - 516 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic
        .zero] x
      + (-60 * x ^ 2 + 60 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic
        .one] x
      + (-6 * x ^ 2 + 102 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic
        .negOne] x
      + (-54 * x ^ 2 + 246 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .quadratic]
        x
      + (-9 * x ^ 3 + 9 * x ^ 2) * i4RayWord [.harmonic .negOne, .harmonic .negOne] x
      + (-120 * x ^ 2 + 294 * x) * i4RayWord [.harmonic .negOne, .harmonic .negOne,
        .harmonic .zero] x
      + (-126 * x ^ 2 + 288 * x) * i4RayWord [.harmonic .negOne, .harmonic .negOne,
        .harmonic .negOne] x
      + (36 * x ^ 2 - 216 * x) * i4RayWord [.harmonic .negOne, .harmonic .negOne,
        .quadratic] x
      + (-18 * x ^ 2 + 30 * x) * i4RayWord [.harmonic .negOne, .quadratic, .harmonic .zero]
        x
      + (18 * x ^ 2 - 108 * x) * i4RayWord [.harmonic .negOne, .quadratic, .harmonic
        .negOne] x := by
  simp only [i4P1RayNumerator03, i4_p1_ray_d_06 hx, i4_p1_ray_d_11 hx, i4_p1_ray_d_22 hx,
    i4_p1_ray_d_28 hx, i4_p1_ray_l_02 hx, i4_p1_ray_l_03 hx]
  linear_combination
    (78 * x ^ 2 - 96 * x) * i4_p1_ray_shuffle_0_N0 hx
    + (-12 * x ^ 2 + 30 * x) * i4_p1_ray_shuffle_0_NN hx
    + (-18 * x ^ 2 + 30 * x) * i4_p1_ray_shuffle_0_NQ hx
    + (18 * x ^ 2 + 6 * x) * i4_p1_ray_shuffle_00_0 hx
    + (12 * x ^ 2 - 324 * x) * i4_p1_ray_shuffle_00_N hx
    + (60 * x ^ 2 - 60 * x) * i4_p1_ray_shuffle_01_0 hx
    + (-60 * x ^ 2 + 60 * x) * i4_p1_ray_shuffle_01_N hx
    + (-60 * x ^ 2 + 60 * x) * i4_p1_ray_shuffle_0N_0 hx
    + (60 * x ^ 2 - 60 * x) * i4_p1_ray_shuffle_0N_N hx
    + (36 * x ^ 2 - 60 * x) * i4_p1_ray_shuffle_0Q_0 hx
    + (-36 * x ^ 2 + 216 * x) * i4_p1_ray_shuffle_0Q_N hx
    + (-54 * x ^ 2 + 132 * x) * i4_p1_ray_shuffle_N0_N hx
    + (-42 * x ^ 2 + 96 * x) * i4_p1_ray_shuffle_NN_N hx
    + (18 * x ^ 2 - 108 * x) * i4_p1_ray_shuffle_NQ_N hx

end QED.ThreeLoopE

end
