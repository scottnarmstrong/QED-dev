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

/-- Terms 97 through 104 in the numerator of the mapped ray. -/
noncomputable def i4P1RayNumerator12 (x : ℝ) : ℝ :=
  (6 * x ^ 2 + 6 * x) * (i4Trilog (-(x - 1) * (x + 1)))
    + (-30 * x) * (i4Trilog (-1 / (x * (x + 1))))
    + (-30 * x ^ 2 + 30 * x) * (i4Trilog (x / (x + 1) ^ 2))
    + (-144 * x ^ 2 + 144 * x) * (i4Trilog (x))
    + (-30 * x ^ 2) * (i4Trilog (-x * (x + 1)))
    + (30 * x ^ 2 + 30 * x) * (i4Trilog ((x + 1) / (x ^ 2 + x + 1)))
    + (6 * x ^ 2 - 6 * x) * (i4Trilog (-1 / x))
    + (132 * x ^ 2 - 108 * x) * (i4Trilog (1 / (x + 1)))

theorem i4_p1_ray_numerator_12 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4P1RayNumerator12 x =
      168 * x ^ 2 * zeta3 - 72 * x * zeta3
      + (π ^ 2 * x ^ 2 - 6 * π ^ 2 * x) * i4RayWord [.harmonic .zero] x
      + (6 * x ^ 2 - 36 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic .zero]
        x
      + (-144 * x ^ 2 + 144 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic
        .one] x
      + (-66 * x ^ 2 + 36 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic
        .negOne] x
      + (60 * x ^ 2) * i4RayWord [.harmonic .zero, .harmonic .zero, .quadratic] x
      + (-30 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic .zero] x
      + (120 * x ^ 2 - 150 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic
        .negOne] x
      + (-30 * x ^ 2 + 90 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .quadratic]
        x
      + (-π ^ 2 * x ^ 2 - π ^ 2 * x) * i4RayWord [.harmonic .one] x
      + (-12 * x ^ 2 - 12 * x) * i4RayWord [.harmonic .one, .harmonic .one, .harmonic .zero]
        x
      + (12 * x ^ 2 + 12 * x) * i4RayWord [.harmonic .one, .harmonic .negOne, .harmonic
        .zero] x
      + (-16 * π ^ 2 * x ^ 2 + 19 * π ^ 2 * x) * i4RayWord [.harmonic .negOne] x
      + (-30 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic .zero] x
      + (120 * x ^ 2 - 150 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic
        .negOne] x
      + (-30 * x ^ 2 + 90 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .quadratic]
        x
      + (12 * x ^ 2 + 12 * x) * i4RayWord [.harmonic .negOne, .harmonic .one, .harmonic
        .zero] x
      + (-204 * x ^ 2 + 6 * x) * i4RayWord [.harmonic .negOne, .harmonic .negOne, .harmonic
        .zero] x
      + (-108 * x ^ 2 + 102 * x) * i4RayWord [.harmonic .negOne, .harmonic .negOne,
        .harmonic .negOne] x
      + (180 * x ^ 2 - 60 * x) * i4RayWord [.harmonic .negOne, .harmonic .negOne,
        .quadratic] x
      + (60 * x ^ 2 + 60 * x) * i4RayWord [.harmonic .negOne, .quadratic, .harmonic .zero] x
      + (-30 * x ^ 2 - 30 * x) * i4RayWord [.harmonic .negOne, .quadratic, .quadratic] x
      + (-5 * π ^ 2 * x ^ 2 - 5 * π ^ 2 * x) * i4RayWord [.quadratic] x
      + (60 * x ^ 2 + 60 * x) * i4RayWord [.quadratic, .harmonic .negOne, .harmonic .zero] x
      + (-30 * x ^ 2 - 30 * x) * i4RayWord [.quadratic, .harmonic .negOne, .quadratic] x
      + (-60 * x ^ 2 - 60 * x) * i4RayWord [.quadratic, .quadratic, .harmonic .zero] x
      + (30 * x ^ 2 + 30 * x) * i4RayWord [.quadratic, .quadratic, .quadratic] x := by
  simp only [i4P1RayNumerator12, i4_p1_ray_t_35 hx, i4_p1_ray_t_40 hx, i4_p1_ray_t_42 hx,
    i4_p1_ray_t_43 hx, i4_p1_ray_t_45 hx, i4_p1_ray_t_48 hx, i4_p1_ray_t_50 hx,
    i4_p1_ray_t_56 hx]
  ring

/-- Terms 105 through 112 in the numerator of the mapped ray. -/
noncomputable def i4P1RayNumerator13 (x : ℝ) : ℝ :=
  (30 * x) * (i4Trilog (-(x + 1) / x ^ 2))
    + (-36 * x ^ 2 + 36 * x) * (i4Trilog ((x - 1) / x))
    + (-12 * x ^ 2 - 12 * x) * (i4Trilog (1 - x))
    + (18 * x ^ 2 - 6 * x) * (i4Trilog ((x - 1) * (x + 1) / x ^ 2))
    + (108 * x ^ 2 - 132 * x) * (i4Trilog (x / (x + 1)))
    + (-30 * x ^ 2 + 30 * x) * (i4Trilog ((x ^ 2 + x + 1) / (x + 1) ^ 2))
    + (-24 * x ^ 2) * (i4Trilog (x ^ 2 / ((x - 1) * (x + 1))))
    + (30 * x ^ 2) * (i4Trilog (-x ^ 2 / (x + 1)))

theorem i4_p1_ray_numerator_13 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4P1RayNumerator13 x =
      -42 * x ^ 2 * zeta3 + 18 * x * zeta3
      + (14 * π ^ 2 * x) * i4RayWord [.harmonic .zero] x
      + (108 * x ^ 2 + 228 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic
        .zero] x
      + (96 * x ^ 2) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic .one] x
      + (132 * x ^ 2 - 132 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic
        .negOne] x
      + (-120 * x ^ 2 - 120 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .quadratic]
        x
      + (36 * x ^ 2 + 12 * x) * i4RayWord [.harmonic .zero, .harmonic .one, .harmonic .zero]
        x
      + (48 * x ^ 2) * i4RayWord [.harmonic .zero, .harmonic .one, .harmonic .one] x
      + (-48 * x ^ 2) * i4RayWord [.harmonic .zero, .harmonic .one, .harmonic .negOne] x
      + (-72 * x ^ 2 - 96 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic
        .zero] x
      + (-48 * x ^ 2) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic .one] x
      + (-120 * x ^ 2 + 132 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic
        .negOne] x
      + (60 * x ^ 2 + 60 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .quadratic] x
      + (-π ^ 2 * x ^ 2 + 7 * π ^ 2 * x) * i4RayWord [.harmonic .one] x
      + (36 * x ^ 2 + 12 * x) * i4RayWord [.harmonic .one, .harmonic .zero, .harmonic .zero]
        x
      + (48 * x ^ 2) * i4RayWord [.harmonic .one, .harmonic .zero, .harmonic .one] x
      + (-48 * x ^ 2) * i4RayWord [.harmonic .one, .harmonic .zero, .harmonic .negOne] x
      + (12 * x ^ 2 + 36 * x) * i4RayWord [.harmonic .one, .harmonic .one, .harmonic .zero]
        x
      + (24 * x ^ 2) * i4RayWord [.harmonic .one, .harmonic .one, .harmonic .one] x
      + (-24 * x ^ 2) * i4RayWord [.harmonic .one, .harmonic .one, .harmonic .negOne] x
      + (-36 * x ^ 2 + 12 * x) * i4RayWord [.harmonic .one, .harmonic .negOne, .harmonic
        .zero] x
      + (-24 * x ^ 2) * i4RayWord [.harmonic .one, .harmonic .negOne, .harmonic .one] x
      + (24 * x ^ 2) * i4RayWord [.harmonic .one, .harmonic .negOne, .harmonic .negOne] x
      + (7 * π ^ 2 * x ^ 2 - 14 * π ^ 2 * x) * i4RayWord [.harmonic .negOne] x
      + (-72 * x ^ 2 - 96 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic
        .zero] x
      + (-48 * x ^ 2) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic .one] x
      + (-120 * x ^ 2 + 132 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .harmonic
        .negOne] x
      + (60 * x ^ 2 + 60 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .quadratic] x
      + (-36 * x ^ 2 + 12 * x) * i4RayWord [.harmonic .negOne, .harmonic .one, .harmonic
        .zero] x
      + (-24 * x ^ 2) * i4RayWord [.harmonic .negOne, .harmonic .one, .harmonic .one] x
      + (24 * x ^ 2) * i4RayWord [.harmonic .negOne, .harmonic .one, .harmonic .negOne] x
      + (156 * x ^ 2 - 72 * x) * i4RayWord [.harmonic .negOne, .harmonic .negOne, .harmonic
        .zero] x
      + (24 * x ^ 2) * i4RayWord [.harmonic .negOne, .harmonic .negOne, .harmonic .one] x
      + (-126 * x ^ 2 + 108 * x) * i4RayWord [.harmonic .negOne, .harmonic .negOne,
        .harmonic .negOne] x
      + (-30 * x ^ 2 - 30 * x) * i4RayWord [.harmonic .negOne, .harmonic .negOne,
        .quadratic] x
      + (-60 * x ^ 2 + 60 * x) * i4RayWord [.harmonic .negOne, .quadratic, .harmonic .zero]
        x
      + (120 * x ^ 2 - 120 * x) * i4RayWord [.harmonic .negOne, .quadratic, .harmonic
        .negOne] x
      + (-5 * π ^ 2 * x ^ 2 + 5 * π ^ 2 * x) * i4RayWord [.quadratic] x
      + (-60 * x ^ 2 + 60 * x) * i4RayWord [.quadratic, .harmonic .negOne, .harmonic .zero]
        x
      + (120 * x ^ 2 - 120 * x) * i4RayWord [.quadratic, .harmonic .negOne, .harmonic
        .negOne] x
      + (30 * x ^ 2 - 30 * x) * i4RayWord [.quadratic, .quadratic, .harmonic .zero] x
      + (-60 * x ^ 2 + 60 * x) * i4RayWord [.quadratic, .quadratic, .harmonic .negOne] x := by
  simp only [i4P1RayNumerator13, i4_p1_ray_t_36 hx, i4_p1_ray_t_37 hx, i4_p1_ray_t_38 hx,
    i4_p1_ray_t_39 hx, i4_p1_ray_t_46 hx, i4_p1_ray_t_47 hx, i4_p1_ray_t_53 hx,
    i4_p1_ray_t_55 hx]
  ring

/-- Terms 113 through 120 in the numerator of the mapped ray. -/
noncomputable def i4P1RayNumerator14 (x : ℝ) : ℝ :=
  (54 * x ^ 2 - 54 * x) * (i4Trilog (x ^ 2))
    + (-30 * x ^ 2 - 30 * x) * (i4Trilog (1 / (x ^ 2 + x + 1)))
    + (30 * x ^ 2 + 30 * x) * (i4Trilog (x ^ 2 / (x ^ 2 + x + 1)))
    + (-30 * x ^ 2 + 30 * x) * (i4Trilog (-(x ^ 2 + x + 1) / x))
    + (48 * x ^ 2 - 24 * x) * (i4Trilog (x / (x - 1)))
    + (6 * x ^ 2 - 6 * x) * (i4Trilog (-x))
    + (-30 * x ^ 2 - 30 * x) * (i4Trilog (x * (x + 1) / (x ^ 2 + x + 1)))
    + (-9 * x ^ 2 + 9 * x) * (π ^ 2)

theorem i4_p1_ray_numerator_14 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4P1RayNumerator14 x =
      -30 * x ^ 2 * zeta3 - 9 * π ^ 2 * x ^ 2 - 30 * x * zeta3 + 9 * π ^ 2 * x
      + (-5 * π ^ 2 * x ^ 2 + 5 * π ^ 2 * x) * i4RayWord [.harmonic .zero] x
      + (-30 * x ^ 2 + 30 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic
        .zero] x
      + (168 * x ^ 2 - 192 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic
        .one] x
      + (-282 * x ^ 2 + 42 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic
        .negOne] x
      + (90 * x ^ 2 + 90 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .quadratic] x
      + (-48 * x ^ 2 + 24 * x) * i4RayWord [.harmonic .zero, .harmonic .one, .harmonic .one]
        x
      + (-30 * x ^ 2 - 30 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .quadratic]
        x
      + (30 * x ^ 2 - 30 * x) * i4RayWord [.harmonic .zero, .quadratic, .harmonic .zero] x
      + (120 * x) * i4RayWord [.harmonic .zero, .quadratic, .harmonic .negOne] x
      + (-30 * x ^ 2 - 30 * x) * i4RayWord [.harmonic .zero, .quadratic, .quadratic] x
      + (-48 * x ^ 2 + 24 * x) * i4RayWord [.harmonic .one, .harmonic .zero, .harmonic .one]
        x
      + (-48 * x ^ 2 + 24 * x) * i4RayWord [.harmonic .one, .harmonic .one, .harmonic .one]
        x
      + (-30 * x ^ 2 - 30 * x) * i4RayWord [.harmonic .negOne, .harmonic .zero, .quadratic]
        x
      + (-30 * x ^ 2 - 30 * x) * i4RayWord [.harmonic .negOne, .harmonic .negOne,
        .quadratic] x
      + (30 * x ^ 2 + 30 * x) * i4RayWord [.harmonic .negOne, .quadratic, .quadratic] x
      + (10 * π ^ 2 * x ^ 2) * i4RayWord [.quadratic] x
      + (30 * x ^ 2 - 30 * x) * i4RayWord [.quadratic, .harmonic .zero, .harmonic .zero] x
      + (120 * x) * i4RayWord [.quadratic, .harmonic .zero, .harmonic .negOne] x
      + (-30 * x ^ 2 - 30 * x) * i4RayWord [.quadratic, .harmonic .zero, .quadratic] x
      + (30 * x ^ 2 + 30 * x) * i4RayWord [.quadratic, .harmonic .negOne, .quadratic] x
      + (60 * x) * i4RayWord [.quadratic, .quadratic, .harmonic .zero] x
      + (60 * x ^ 2 - 60 * x) * i4RayWord [.quadratic, .quadratic, .harmonic .negOne] x
      + (-30 * x ^ 2 - 30 * x) * i4RayWord [.quadratic, .quadratic, .quadratic] x := by
  simp only [i4P1RayNumerator14, i4_p1_ray_t_41 hx, i4_p1_ray_t_44 hx, i4_p1_ray_t_49 hx,
    i4_p1_ray_t_51 hx, i4_p1_ray_t_52 hx, i4_p1_ray_t_54 hx, i4_p1_ray_t_57 hx]
  ring

/-- Terms 121 through 124 in the numerator of the mapped ray. -/
noncomputable def i4P1RayNumerator15 (x : ℝ) : ℝ :=
  (-6 * x ^ 2 + 6 * x) * ((π ^ 2) * (log (-(x - 1) / (x + 1))))
    + (2 * x ^ 2 - 3 * x) * ((π ^ 2) * (log (1 / (x + 1))))
    + (17 * x ^ 2 - 4 * x) * ((π ^ 2) * (log (x / (x + 1))))
    + (-84 * x ^ 2 + 84 * x) * (zeta3)

theorem i4_p1_ray_numerator_15 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4P1RayNumerator15 x =
      -84 * x ^ 2 * zeta3 + 84 * x * zeta3
      + (17 * π ^ 2 * x ^ 2 - 4 * π ^ 2 * x) * i4RayWord [.harmonic .zero] x
      + (6 * π ^ 2 * x ^ 2 - 6 * π ^ 2 * x) * i4RayWord [.harmonic .one] x
      + (-13 * π ^ 2 * x ^ 2 + π ^ 2 * x) * i4RayWord [.harmonic .negOne] x := by
  simp only [i4P1RayNumerator15, i4_p1_ray_l_01 hx, i4_p1_ray_l_02 hx, i4_p1_ray_l_03 hx]
  ring

end QED.ThreeLoopE

end
