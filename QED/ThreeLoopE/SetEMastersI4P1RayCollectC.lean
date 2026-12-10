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

/-- Terms 65 through 72 in the numerator of the mapped ray. -/
noncomputable def i4P1RayNumerator08 (x : ℝ) : ℝ :=
  (18 * x ^ 2) * ((i4RealDilog (-(x ^ 2 + x + 1) / x)) * (log (x / (x + 1))))
    + (30 * x ^ 2 - 30 * x) * ((i4RealDilog (-(x ^ 2 + x + 1) / x)) * (log ((x ^ 2 + x + 1)
        / (x + 1) ^ 2)))
    + (9 * x ^ 3 - 9 * x ^ 2) * (i4RealDilog (-1 / (x - 1)))
    + (-42 * x ^ 2 + 30 * x) * ((i4RealDilog (-1 / (x - 1))) * (log (1 / (x + 1))))
    + (-42 * x ^ 2 + 30 * x) * ((i4RealDilog (-1 / (x - 1))) * (log (x / (x + 1))))
    + (9 * x - 9) * (i4RealDilog (x / (x - 1)))
    + (-12 * x ^ 2 + 12 * x) * ((i4RealDilog (x / (x - 1))) * (log (-(x - 1) / (x + 1))))
    + (-30 * x ^ 2 + 42 * x) * ((i4RealDilog (x / (x - 1))) * (log (1 / (x + 1))))

theorem i4_p1_ray_numerator_08 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4P1RayNumerator08 x =
      3 * π ^ 2 * x ^ 3 / 2 - 3 * π ^ 2 * x ^ 2 / 2
      + (-10 * π ^ 2 * x ^ 2 + 5 * π ^ 2 * x) * i4RayWord [.harmonic .zero] x
      + (-54 * x ^ 2) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic .zero] x
      + (150 * x ^ 2 - 60 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic
        .negOne] x
      + (-30 * x ^ 2 + 30 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .quadratic] x
      + (9 - 9 * x) * i4RayWord [.harmonic .zero, .harmonic .one] x
      + (42 * x ^ 2 - 30 * x) * i4RayWord [.harmonic .zero, .harmonic .one, .harmonic .zero]
        x
      + (18 * x ^ 2 - 6 * x) * i4RayWord [.harmonic .zero, .harmonic .one, .harmonic .one] x
      + (-42 * x ^ 2 + 54 * x) * i4RayWord [.harmonic .zero, .harmonic .one, .harmonic
        .negOne] x
      + (114 * x ^ 2 - 60 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic
        .zero] x
      + (-42 * x ^ 2 + 54 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic
        .one] x
      + (-312 * x ^ 2 + 240 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic
        .negOne] x
      + (60 * x ^ 2 - 60 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .quadratic] x
      + (-12 * x ^ 2 + 30 * x) * i4RayWord [.harmonic .zero, .quadratic, .harmonic .zero] x
      + (24 * x ^ 2 - 60 * x) * i4RayWord [.harmonic .zero, .quadratic, .harmonic .negOne] x
      + (-9 * x ^ 3 + 9 * x ^ 2) * i4RayWord [.harmonic .one, .harmonic .zero] x
      + (84 * x ^ 2 - 60 * x) * i4RayWord [.harmonic .one, .harmonic .zero, .harmonic .zero]
        x
      + (30 * x ^ 2 - 18 * x) * i4RayWord [.harmonic .one, .harmonic .zero, .harmonic .one]
        x
      + (-84 * x ^ 2 + 60 * x) * i4RayWord [.harmonic .one, .harmonic .zero, .harmonic
        .negOne] x
      + (-9 * x ^ 3 + 9 * x ^ 2 - 9 * x + 9) * i4RayWord [.harmonic .one, .harmonic .one] x
      + (42 * x ^ 2 - 30 * x) * i4RayWord [.harmonic .one, .harmonic .one, .harmonic .zero]
        x
      + (-36 * x ^ 2 + 36 * x) * i4RayWord [.harmonic .one, .harmonic .one, .harmonic .one]
        x
      + (-126 * x ^ 2 + 114 * x) * i4RayWord [.harmonic .one, .harmonic .one, .harmonic
        .negOne] x
      + (-84 * x ^ 2 + 60 * x) * i4RayWord [.harmonic .one, .harmonic .negOne, .harmonic
        .zero] x
      + (-126 * x ^ 2 + 114 * x) * i4RayWord [.harmonic .one, .harmonic .negOne, .harmonic
        .one] x
      + (27 * π ^ 2 * x ^ 2 - 20 * π ^ 2 * x) * i4RayWord [.harmonic .negOne] x
      + (78 * x ^ 2 - 60 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic
        .zero] x
      + (-42 * x ^ 2 + 54 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic
        .one] x
      + (-156 * x ^ 2 + 120 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic
        .negOne] x
      + (-84 * x ^ 2 + 60 * x) * i4RayWord [.harmonic .negOne, .harmonic .one, .harmonic
        .zero] x
      + (-126 * x ^ 2 + 114 * x) * i4RayWord [.harmonic .negOne, .harmonic .one, .harmonic
        .one] x
      + (-78 * x ^ 2 + 60 * x) * i4RayWord [.harmonic .negOne, .quadratic, .harmonic .zero]
        x
      + (156 * x ^ 2 - 120 * x) * i4RayWord [.harmonic .negOne, .quadratic, .harmonic
        .negOne] x
      + (-5 * π ^ 2 * x ^ 2 + 5 * π ^ 2 * x) * i4RayWord [.quadratic] x
      + (6 * x ^ 2 + 30 * x) * i4RayWord [.quadratic, .harmonic .zero, .harmonic .zero] x
      + (-54 * x ^ 2) * i4RayWord [.quadratic, .harmonic .zero, .harmonic .negOne] x
      + (30 * x ^ 2 - 30 * x) * i4RayWord [.quadratic, .harmonic .zero, .quadratic] x
      + (-114 * x ^ 2 + 60 * x) * i4RayWord [.quadratic, .harmonic .negOne, .harmonic .zero]
        x
      + (312 * x ^ 2 - 240 * x) * i4RayWord [.quadratic, .harmonic .negOne, .harmonic
        .negOne] x
      + (-60 * x ^ 2 + 60 * x) * i4RayWord [.quadratic, .harmonic .negOne, .quadratic] x
      + (60 * x ^ 2 - 60 * x) * i4RayWord [.quadratic, .quadratic, .harmonic .zero] x
      + (-120 * x ^ 2 + 120 * x) * i4RayWord [.quadratic, .quadratic, .harmonic .negOne] x := by
  simp only [i4P1RayNumerator08, i4_p1_ray_d_13 hx, i4_p1_ray_d_15 hx, i4_p1_ray_d_34 hx,
    i4_p1_ray_l_00 hx, i4_p1_ray_l_01 hx, i4_p1_ray_l_02 hx, i4_p1_ray_l_03 hx]
  linear_combination
    (42 * x ^ 2 - 30 * x) * i4_p1_ray_shuffle_0_10 hx
    + (42 * x ^ 2 - 30 * x) * i4_p1_ray_shuffle_0_11 hx
    + (18 * x ^ 2) * i4_p1_ray_shuffle_0_Q0 hx
    + (-36 * x ^ 2) * i4_p1_ray_shuffle_0_QN hx
    + (-18 * x ^ 2) * i4_p1_ray_shuffle_00_0 hx
    + (78 * x ^ 2 - 60 * x) * i4_p1_ray_shuffle_00_N hx
    + (-30 * x ^ 2 + 30 * x) * i4_p1_ray_shuffle_00_Q hx
    + (-12 * x ^ 2 + 12 * x) * i4_p1_ray_shuffle_01_1 hx
    + (-42 * x ^ 2 + 54 * x) * i4_p1_ray_shuffle_01_N hx
    + (36 * x ^ 2) * i4_p1_ray_shuffle_0N_0 hx
    + (-156 * x ^ 2 + 120 * x) * i4_p1_ray_shuffle_0N_N hx
    + (60 * x ^ 2 - 60 * x) * i4_p1_ray_shuffle_0N_Q hx
    + (-84 * x ^ 2 + 60 * x) * i4_p1_ray_shuffle_10_N hx
    + (-12 * x ^ 2 + 12 * x) * i4_p1_ray_shuffle_11_1 hx
    + (-126 * x ^ 2 + 114 * x) * i4_p1_ray_shuffle_11_N hx
    + (-78 * x ^ 2 + 60 * x) * i4_p1_ray_shuffle_N_Q0 hx
    + (156 * x ^ 2 - 120 * x) * i4_p1_ray_shuffle_N_QN hx
    + (30 * x ^ 2 - 30 * x) * i4_p1_ray_shuffle_Q0_Q hx
    + (-60 * x ^ 2 + 60 * x) * i4_p1_ray_shuffle_QN_Q hx

/-- Terms 73 through 80 in the numerator of the mapped ray. -/
noncomputable def i4P1RayNumerator09 (x : ℝ) : ℝ :=
  (-78 * x ^ 2 + 66 * x) * ((i4RealDilog (x / (x - 1))) * (log (x / (x + 1))))
    + (-9 * x ^ 3 - 45 * x ^ 2 + 18 * x) * (i4RealDilog (-x))
    + (-30 * x ^ 2 - 30 * x) * ((i4RealDilog (-x)) * (log (1 / (x + 1))))
    + (-72 * x ^ 2 + 6 * x) * ((i4RealDilog (-x)) * (log (x / (x + 1))))
    + (30 * x ^ 2) * ((i4RealDilog (x * (x + 1) / (x ^ 2 + x + 1))) * (log (x / (x + 1))))
    + (-30 * x ^ 2 - 30 * x) * ((i4RealDilog (x * (x + 1) / (x ^ 2 + x + 1))) * (log ((x ^ 2
        + x + 1) / (x + 1) ^ 2)))
    + (-36 * x ^ 2 + 36 * x) * (((log (-(x - 1) / (x + 1))) ^ 2) * (log (1 / (x + 1))))
    + (-10 * x ^ 2 + 10 * x) * ((log (-(x - 1) / (x + 1))) ^ 3)

theorem i4_p1_ray_numerator_09 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4P1RayNumerator09 x =
      (156 * x ^ 2 - 132 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic .one]
        x
      + (144 * x ^ 2 - 12 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic
        .negOne] x
      + (60 * x ^ 2) * i4RayWord [.harmonic .zero, .harmonic .zero, .quadratic] x
      + (78 * x ^ 2 - 66 * x) * i4RayWord [.harmonic .zero, .harmonic .one, .harmonic .zero]
        x
      + (78 * x ^ 2 - 66 * x) * i4RayWord [.harmonic .zero, .harmonic .one, .harmonic .one]
        x
      + (-78 * x ^ 2 + 66 * x) * i4RayWord [.harmonic .zero, .harmonic .one, .harmonic
        .negOne] x
      + (9 * x ^ 3 + 45 * x ^ 2 - 18 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne] x
      + (72 * x ^ 2 - 6 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic
        .zero] x
      + (-78 * x ^ 2 + 66 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic
        .one] x
      + (-204 * x ^ 2 - 48 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic
        .negOne] x
      + (60 * x ^ 2 + 60 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .quadratic] x
      + (30 * x ^ 2) * i4RayWord [.harmonic .zero, .quadratic, .harmonic .zero] x
      + (30 * x ^ 2 + 60 * x) * i4RayWord [.harmonic .zero, .quadratic, .harmonic .negOne] x
      + (-90 * x ^ 2 - 60 * x) * i4RayWord [.harmonic .zero, .quadratic, .quadratic] x
      + (78 * x ^ 2 - 66 * x) * i4RayWord [.harmonic .one, .harmonic .zero, .harmonic .one]
        x
      + (78 * x ^ 2 - 66 * x) * i4RayWord [.harmonic .one, .harmonic .one, .harmonic .zero]
        x
      + (60 * x ^ 2 - 60 * x) * i4RayWord [.harmonic .one, .harmonic .one, .harmonic .one] x
      + (54 * x ^ 2 - 66 * x) * i4RayWord [.harmonic .one, .harmonic .one, .harmonic
        .negOne] x
      + (54 * x ^ 2 - 66 * x) * i4RayWord [.harmonic .one, .harmonic .negOne, .harmonic
        .one] x
      + (204 * x ^ 2 - 204 * x) * i4RayWord [.harmonic .one, .harmonic .negOne, .harmonic
        .negOne] x
      + (-78 * x ^ 2 + 66 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic
        .one] x
      + (-102 * x ^ 2 - 24 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic
        .negOne] x
      + (60 * x ^ 2 + 60 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .quadratic] x
      + (54 * x ^ 2 - 66 * x) * i4RayWord [.harmonic .negOne, .harmonic .one, .harmonic
        .one] x
      + (204 * x ^ 2 - 204 * x) * i4RayWord [.harmonic .negOne, .harmonic .one, .harmonic
        .negOne] x
      + (204 * x ^ 2 - 204 * x) * i4RayWord [.harmonic .negOne, .harmonic .negOne, .harmonic
        .one] x
      + (276 * x ^ 2 - 276 * x) * i4RayWord [.harmonic .negOne, .harmonic .negOne, .harmonic
        .negOne] x
      + (60 * x ^ 2 + 120 * x) * i4RayWord [.harmonic .negOne, .harmonic .negOne,
        .quadratic] x
      + (30 * x ^ 2) * i4RayWord [.harmonic .negOne, .quadratic, .harmonic .zero] x
      + (30 * x ^ 2 + 60 * x) * i4RayWord [.harmonic .negOne, .quadratic, .harmonic .negOne]
        x
      + (-90 * x ^ 2 - 120 * x) * i4RayWord [.harmonic .negOne, .quadratic, .quadratic] x
      + (-60 * x ^ 2 - 30 * x) * i4RayWord [.quadratic, .harmonic .zero, .quadratic] x
      + (-60 * x ^ 2 - 90 * x) * i4RayWord [.quadratic, .harmonic .negOne, .quadratic] x
      + (-30 * x ^ 2) * i4RayWord [.quadratic, .quadratic, .harmonic .zero] x
      + (-30 * x ^ 2 - 60 * x) * i4RayWord [.quadratic, .quadratic, .harmonic .negOne] x
      + (90 * x ^ 2 + 90 * x) * i4RayWord [.quadratic, .quadratic, .quadratic] x := by
  simp only [i4P1RayNumerator09, i4_p1_ray_d_18 hx, i4_p1_ray_d_27 hx, i4_p1_ray_d_34 hx,
    i4_p1_ray_l_00 hx, i4_p1_ray_l_01 hx, i4_p1_ray_l_02 hx, i4_p1_ray_l_03 hx]
  linear_combination
    (78 * x ^ 2 - 66 * x) * i4_p1_ray_shuffle_0_11 hx
    + (30 * x ^ 2) * i4_p1_ray_shuffle_0_NQ hx
    + (-30 * x ^ 2) * i4_p1_ray_shuffle_0_QQ hx
    + (78 * x ^ 2 - 66 * x) * i4_p1_ray_shuffle_01_0 hx
    + (-78 * x ^ 2 + 66 * x) * i4_p1_ray_shuffle_01_N hx
    + (72 * x ^ 2 - 6 * x) * i4_p1_ray_shuffle_0N_0 hx
    + (-102 * x ^ 2 - 24 * x) * i4_p1_ray_shuffle_0N_N hx
    + (30 * x ^ 2) * i4_p1_ray_shuffle_0Q_0 hx
    + (30 * x ^ 2 + 60 * x) * i4_p1_ray_shuffle_0Q_N hx
    + (-30 * x ^ 2 - 30 * x) * i4_p1_ray_shuffle_0Q_Q hx
    + (10 * x ^ 2 - 10 * x) * i4_p1_ray_shuffle_1_1_1 hx
    + (66 * x ^ 2 - 66 * x) * i4_p1_ray_shuffle_1_1_N hx
    + (102 * x ^ 2 - 102 * x) * i4_p1_ray_shuffle_1_N_N hx
    + (-78 * x ^ 2 + 66 * x) * i4_p1_ray_shuffle_11_N hx
    + (46 * x ^ 2 - 46 * x) * i4_p1_ray_shuffle_N_N_N hx
    + (-30 * x ^ 2 - 60 * x) * i4_p1_ray_shuffle_N_QQ hx
    + (30 * x ^ 2 + 60 * x) * i4_p1_ray_shuffle_NQ_N hx
    + (-30 * x ^ 2 - 30 * x) * i4_p1_ray_shuffle_NQ_Q hx
    + (30 * x ^ 2 + 30 * x) * i4_p1_ray_shuffle_QQ_Q hx

/-- Terms 81 through 88 in the numerator of the mapped ray. -/
noncomputable def i4P1RayNumerator10 (x : ℝ) : ℝ :=
  (9 * x ^ 3 - 9 * x ^ 2) * ((log (1 / (x + 1))) * (log (-(x - 1) / (x + 1))))
    + (12 * x ^ 2 + 12 * x) * (((log (1 / (x + 1))) ^ 2) * (log (-(x - 1) / (x + 1))))
    + (-60 * x ^ 2) * (((log (1 / (x + 1))) ^ 2) * (log ((x ^ 2 + x + 1) / (x + 1) ^ 2)))
    + (54 * x ^ 2 + 26 * x) * ((log (1 / (x + 1))) ^ 3)
    + (15 * x ^ 2 + 15 * x) * (((log ((x ^ 2 + x + 1) / (x + 1) ^ 2)) ^ 2) * (log (1 / (x +
        1))))
    + (6 * x ^ 2 - 18 * x) * (((log (x / (x + 1))) ^ 2) * (log (-(x - 1) / (x + 1))))
    + (75 * x ^ 2 - 204 * x) * (((log (x / (x + 1))) ^ 2) * (log (1 / (x + 1))))
    + (60 * x) * (((log (x / (x + 1))) ^ 2) * (log ((x ^ 2 + x + 1) / (x + 1) ^ 2)))

theorem i4_p1_ray_numerator_10 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4P1RayNumerator10 x =
      (-12 * x ^ 2 + 36 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic .one]
        x
      + (-162 * x ^ 2 + 204 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic
        .negOne] x
      + (120 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .quadratic] x
      + (-12 * x ^ 2 + 36 * x) * i4RayWord [.harmonic .zero, .harmonic .one, .harmonic
        .zero] x
      + (12 * x ^ 2 - 36 * x) * i4RayWord [.harmonic .zero, .harmonic .one, .harmonic
        .negOne] x
      + (-162 * x ^ 2 + 204 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic
        .zero] x
      + (12 * x ^ 2 - 36 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic
        .one] x
      + (324 * x ^ 2 - 408 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic
        .negOne] x
      + (-120 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .quadratic] x
      + (120 * x) * i4RayWord [.harmonic .zero, .quadratic, .harmonic .zero] x
      + (-120 * x) * i4RayWord [.harmonic .zero, .quadratic, .harmonic .negOne] x
      + (-12 * x ^ 2 + 36 * x) * i4RayWord [.harmonic .one, .harmonic .zero, .harmonic
        .zero] x
      + (12 * x ^ 2 - 36 * x) * i4RayWord [.harmonic .one, .harmonic .zero, .harmonic
        .negOne] x
      + (9 * x ^ 3 - 9 * x ^ 2) * i4RayWord [.harmonic .one, .harmonic .negOne] x
      + (12 * x ^ 2 - 36 * x) * i4RayWord [.harmonic .one, .harmonic .negOne, .harmonic
        .zero] x
      + (-36 * x ^ 2 + 12 * x) * i4RayWord [.harmonic .one, .harmonic .negOne, .harmonic
        .negOne] x
      + (-162 * x ^ 2 + 204 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic
        .zero] x
      + (12 * x ^ 2 - 36 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic
        .one] x
      + (324 * x ^ 2 - 408 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic
        .negOne] x
      + (-120 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .quadratic] x
      + (9 * x ^ 3 - 9 * x ^ 2) * i4RayWord [.harmonic .negOne, .harmonic .one] x
      + (12 * x ^ 2 - 36 * x) * i4RayWord [.harmonic .negOne, .harmonic .one, .harmonic
        .zero] x
      + (-36 * x ^ 2 + 12 * x) * i4RayWord [.harmonic .negOne, .harmonic .one, .harmonic
        .negOne] x
      + (18 * x ^ 3 - 18 * x ^ 2) * i4RayWord [.harmonic .negOne, .harmonic .negOne] x
      + (324 * x ^ 2 - 408 * x) * i4RayWord [.harmonic .negOne, .harmonic .negOne, .harmonic
        .zero] x
      + (-36 * x ^ 2 + 12 * x) * i4RayWord [.harmonic .negOne, .harmonic .negOne, .harmonic
        .one] x
      + (-522 * x ^ 2 + 24 * x) * i4RayWord [.harmonic .negOne, .harmonic .negOne, .harmonic
        .negOne] x
      + (240 * x) * i4RayWord [.harmonic .negOne, .harmonic .negOne, .quadratic] x
      + (-120 * x) * i4RayWord [.harmonic .negOne, .quadratic, .harmonic .zero] x
      + (240 * x) * i4RayWord [.harmonic .negOne, .quadratic, .harmonic .negOne] x
      + (-30 * x ^ 2 - 30 * x) * i4RayWord [.harmonic .negOne, .quadratic, .quadratic] x
      + (120 * x) * i4RayWord [.quadratic, .harmonic .zero, .harmonic .zero] x
      + (-120 * x) * i4RayWord [.quadratic, .harmonic .zero, .harmonic .negOne] x
      + (-120 * x) * i4RayWord [.quadratic, .harmonic .negOne, .harmonic .zero] x
      + (240 * x) * i4RayWord [.quadratic, .harmonic .negOne, .harmonic .negOne] x
      + (-30 * x ^ 2 - 30 * x) * i4RayWord [.quadratic, .harmonic .negOne, .quadratic] x
      + (-30 * x ^ 2 - 30 * x) * i4RayWord [.quadratic, .quadratic, .harmonic .negOne] x := by
  simp only [i4P1RayNumerator10, i4_p1_ray_l_00 hx, i4_p1_ray_l_01 hx, i4_p1_ray_l_02 hx,
    i4_p1_ray_l_03 hx]
  linear_combination
    (-6 * x ^ 2 + 18 * x) * i4_p1_ray_shuffle_0_0_1 hx
    + (-81 * x ^ 2 + 102 * x) * i4_p1_ray_shuffle_0_0_N hx
    + (60 * x) * i4_p1_ray_shuffle_0_0_Q hx
    + (12 * x ^ 2 - 36 * x) * i4_p1_ray_shuffle_0_1_N hx
    + (162 * x ^ 2 - 204 * x) * i4_p1_ray_shuffle_0_N_N hx
    + (-120 * x) * i4_p1_ray_shuffle_0_N_Q hx
    + (9 * x ^ 3 - 9 * x ^ 2) * i4_p1_ray_shuffle_1_N hx
    + (-18 * x ^ 2 + 6 * x) * i4_p1_ray_shuffle_1_N_N hx
    + (9 * x ^ 3 - 9 * x ^ 2) * i4_p1_ray_shuffle_N_N hx
    + (-87 * x ^ 2 + 4 * x) * i4_p1_ray_shuffle_N_N_N hx
    + (120 * x) * i4_p1_ray_shuffle_N_N_Q hx
    + (-15 * x ^ 2 - 15 * x) * i4_p1_ray_shuffle_N_Q_Q hx

/-- Terms 89 through 96 in the numerator of the mapped ray. -/
noncomputable def i4P1RayNumerator11 (x : ℝ) : ℝ :=
  (-59 * x ^ 2 - 19 * x) * ((log (x / (x + 1))) ^ 3)
    + (9 * x - 9) * ((log (x / (x + 1))) * (log (-(x - 1) / (x + 1))))
    + (-36 * x ^ 2 + 24 * x) * (((log (-(x - 1) / (x + 1))) ^ 2) * (log (x / (x + 1))))
    + (144 * x ^ 2 - 144 * x) * ((log (1 / (x + 1))) * (log (x / (x + 1))) * (log (-(x - 1)
        / (x + 1))))
    + (-9 * x ^ 3 + 9 * x ^ 2 - 9 * x + 9) * ((log (1 / (x + 1))) * (log (x / (x + 1))))
    + (117 * x ^ 2 + 18 * x) * (((log (1 / (x + 1))) ^ 2) * (log (x / (x + 1))))
    + (-90 * x ^ 2 + 90 * x) * ((log (1 / (x + 1))) * (log (x / (x + 1))) * (log ((x ^ 2 + x
        + 1) / (x + 1) ^ 2)))
    + (-15 * x ^ 2 - 15 * x) * (((log ((x ^ 2 + x + 1) / (x + 1) ^ 2)) ^ 2) * (log (x / (x +
        1))))

theorem i4_p1_ray_numerator_11 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4P1RayNumerator11 x =
      (-354 * x ^ 2 - 114 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic
        .zero] x
      + (354 * x ^ 2 + 114 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic
        .negOne] x
      + (9 - 9 * x) * i4RayWord [.harmonic .zero, .harmonic .one] x
      + (-72 * x ^ 2 + 48 * x) * i4RayWord [.harmonic .zero, .harmonic .one, .harmonic .one]
        x
      + (72 * x ^ 2 - 96 * x) * i4RayWord [.harmonic .zero, .harmonic .one, .harmonic
        .negOne] x
      + (9 * x ^ 3 - 9 * x ^ 2) * i4RayWord [.harmonic .zero, .harmonic .negOne] x
      + (354 * x ^ 2 + 114 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic
        .zero] x
      + (72 * x ^ 2 - 96 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic
        .one] x
      + (-384 * x ^ 2 - 78 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic
        .negOne] x
      + (150 * x ^ 2 - 30 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .quadratic]
        x
      + (150 * x ^ 2 - 30 * x) * i4RayWord [.harmonic .zero, .quadratic, .harmonic .negOne]
        x
      + (-30 * x ^ 2 - 30 * x) * i4RayWord [.harmonic .zero, .quadratic, .quadratic] x
      + (9 - 9 * x) * i4RayWord [.harmonic .one, .harmonic .zero] x
      + (-72 * x ^ 2 + 48 * x) * i4RayWord [.harmonic .one, .harmonic .zero, .harmonic .one]
        x
      + (72 * x ^ 2 - 96 * x) * i4RayWord [.harmonic .one, .harmonic .zero, .harmonic
        .negOne] x
      + (-72 * x ^ 2 + 48 * x) * i4RayWord [.harmonic .one, .harmonic .one, .harmonic .zero]
        x
      + (72 * x ^ 2 - 48 * x) * i4RayWord [.harmonic .one, .harmonic .one, .harmonic
        .negOne] x
      + (9 * x - 9) * i4RayWord [.harmonic .one, .harmonic .negOne] x
      + (72 * x ^ 2 - 96 * x) * i4RayWord [.harmonic .one, .harmonic .negOne, .harmonic
        .zero] x
      + (72 * x ^ 2 - 48 * x) * i4RayWord [.harmonic .one, .harmonic .negOne, .harmonic
        .one] x
      + (-144 * x ^ 2 + 192 * x) * i4RayWord [.harmonic .one, .harmonic .negOne, .harmonic
        .negOne] x
      + (9 * x ^ 3 - 9 * x ^ 2) * i4RayWord [.harmonic .negOne, .harmonic .zero] x
      + (354 * x ^ 2 + 114 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic
        .zero] x
      + (72 * x ^ 2 - 96 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic
        .one] x
      + (-384 * x ^ 2 - 78 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic
        .negOne] x
      + (150 * x ^ 2 - 30 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .quadratic]
        x
      + (9 * x - 9) * i4RayWord [.harmonic .negOne, .harmonic .one] x
      + (72 * x ^ 2 - 96 * x) * i4RayWord [.harmonic .negOne, .harmonic .one, .harmonic
        .zero] x
      + (72 * x ^ 2 - 48 * x) * i4RayWord [.harmonic .negOne, .harmonic .one, .harmonic
        .one] x
      + (-144 * x ^ 2 + 192 * x) * i4RayWord [.harmonic .negOne, .harmonic .one, .harmonic
        .negOne] x
      + (-18 * x ^ 3 + 18 * x ^ 2) * i4RayWord [.harmonic .negOne, .harmonic .negOne] x
      + (-384 * x ^ 2 - 78 * x) * i4RayWord [.harmonic .negOne, .harmonic .negOne, .harmonic
        .zero] x
      + (-144 * x ^ 2 + 192 * x) * i4RayWord [.harmonic .negOne, .harmonic .negOne,
        .harmonic .one] x
      + (444 * x ^ 2 + 6 * x) * i4RayWord [.harmonic .negOne, .harmonic .negOne, .harmonic
        .negOne] x
      + (-300 * x ^ 2 + 60 * x) * i4RayWord [.harmonic .negOne, .harmonic .negOne,
        .quadratic] x
      + (150 * x ^ 2 - 30 * x) * i4RayWord [.harmonic .negOne, .quadratic, .harmonic .zero]
        x
      + (-300 * x ^ 2 + 60 * x) * i4RayWord [.harmonic .negOne, .quadratic, .harmonic
        .negOne] x
      + (30 * x ^ 2 + 30 * x) * i4RayWord [.harmonic .negOne, .quadratic, .quadratic] x
      + (150 * x ^ 2 - 30 * x) * i4RayWord [.quadratic, .harmonic .zero, .harmonic .negOne]
        x
      + (-30 * x ^ 2 - 30 * x) * i4RayWord [.quadratic, .harmonic .zero, .quadratic] x
      + (150 * x ^ 2 - 30 * x) * i4RayWord [.quadratic, .harmonic .negOne, .harmonic .zero]
        x
      + (-300 * x ^ 2 + 60 * x) * i4RayWord [.quadratic, .harmonic .negOne, .harmonic
        .negOne] x
      + (30 * x ^ 2 + 30 * x) * i4RayWord [.quadratic, .harmonic .negOne, .quadratic] x
      + (-30 * x ^ 2 - 30 * x) * i4RayWord [.quadratic, .quadratic, .harmonic .zero] x
      + (30 * x ^ 2 + 30 * x) * i4RayWord [.quadratic, .quadratic, .harmonic .negOne] x := by
  simp only [i4P1RayNumerator11, i4_p1_ray_l_00 hx, i4_p1_ray_l_01 hx, i4_p1_ray_l_02 hx,
    i4_p1_ray_l_03 hx]
  linear_combination
    (-59 * x ^ 2 - 19 * x) * i4_p1_ray_shuffle_0_0_0 hx
    + (177 * x ^ 2 + 57 * x) * i4_p1_ray_shuffle_0_0_N hx
    + (9 - 9 * x) * i4_p1_ray_shuffle_0_1 hx
    + (-36 * x ^ 2 + 24 * x) * i4_p1_ray_shuffle_0_1_1 hx
    + (72 * x ^ 2 - 96 * x) * i4_p1_ray_shuffle_0_1_N hx
    + (9 * x ^ 3 - 9 * x ^ 2) * i4_p1_ray_shuffle_0_N hx
    + (-192 * x ^ 2 - 39 * x) * i4_p1_ray_shuffle_0_N_N hx
    + (150 * x ^ 2 - 30 * x) * i4_p1_ray_shuffle_0_N_Q hx
    + (-15 * x ^ 2 - 15 * x) * i4_p1_ray_shuffle_0_Q_Q hx
    + (36 * x ^ 2 - 24 * x) * i4_p1_ray_shuffle_1_1_N hx
    + (9 * x - 9) * i4_p1_ray_shuffle_1_N hx
    + (-72 * x ^ 2 + 96 * x) * i4_p1_ray_shuffle_1_N_N hx
    + (-9 * x ^ 3 + 9 * x ^ 2) * i4_p1_ray_shuffle_N_N hx
    + (74 * x ^ 2 + x) * i4_p1_ray_shuffle_N_N_N hx
    + (-150 * x ^ 2 + 30 * x) * i4_p1_ray_shuffle_N_N_Q hx
    + (15 * x ^ 2 + 15 * x) * i4_p1_ray_shuffle_N_Q_Q hx

end QED.ThreeLoopE

end
