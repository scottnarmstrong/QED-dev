/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1RayCollectA
public import QED.ThreeLoopE.SetEMastersI4P1RayCollectB
public import QED.ThreeLoopE.SetEMastersI4P1RayCollectC
public import QED.ThreeLoopE.SetEMastersI4P1RayCollectD
public import QED.ThreeLoopE.SetEMastersI4P1OuterHPL

/-!
# Set (e), master I₄: the closed mapped linear ray
-/

@[expose] public section

open Set Real QED.Polylog QED.Polylog.HPL

namespace QED.ThreeLoopE

/-- The linear ray after the reciprocal endpoints and the fractional-linear map. -/
noncomputable def i4P1ClosedMappedRay (x : ℝ) : ℝ :=
  (i4P1RayNumerator00 x + i4P1RayNumerator01 x + i4P1RayNumerator02 x + i4P1RayNumerator03 x
    + i4P1RayNumerator04 x + i4P1RayNumerator05 x + i4P1RayNumerator06 x +
    i4P1RayNumerator07 x + i4P1RayNumerator08 x + i4P1RayNumerator09 x + i4P1RayNumerator10
    x + i4P1RayNumerator11 x + i4P1RayNumerator12 x + i4P1RayNumerator13 x +
    i4P1RayNumerator14 x + i4P1RayNumerator15 x) / (6 * x ^ 2 * (x - 1))

private theorem i4_p1_ray_total_numerator {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4P1RayNumerator00 x + i4P1RayNumerator01 x + i4P1RayNumerator02 x + i4P1RayNumerator03
      x + i4P1RayNumerator04 x + i4P1RayNumerator05 x + i4P1RayNumerator06 x +
      i4P1RayNumerator07 x + i4P1RayNumerator08 x + i4P1RayNumerator09 x +
      i4P1RayNumerator10 x + i4P1RayNumerator11 x + i4P1RayNumerator12 x +
      i4P1RayNumerator13 x + i4P1RayNumerator14 x + i4P1RayNumerator15 x =
      3 * π ^ 2 * x ^ 3 + 12 * x ^ 2 * zeta3 - 9 * π ^ 2 * x ^ 2
      + (-36 * x ^ 2) * i4RayWord [.harmonic .zero, .harmonic .zero] x
      + (-36 * x ^ 2) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic .zero] x
      + (-24 * x ^ 2 + 48 * x) * i4RayWord [.harmonic .zero, .harmonic .zero, .harmonic
        .negOne] x
      + (-36 * x ^ 2 + 36 * x) * i4RayWord [.harmonic .zero, .harmonic .one, .harmonic
        .zero] x
      + (36 * x ^ 3 + 36 * x ^ 2) * i4RayWord [.harmonic .zero, .harmonic .negOne] x
      + (60 * x ^ 2 - 12 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic
        .zero] x
      + (-48 * x ^ 2 - 48 * x) * i4RayWord [.harmonic .zero, .harmonic .negOne, .harmonic
        .negOne] x
      + (2 * π ^ 2 * x ^ 2 + 2 * π ^ 2 * x) * i4RayWord [.harmonic .one] x
      + (18 * x ^ 3 - 18 * x ^ 2 - 18 * x + 18) * i4RayWord [.harmonic .one, .harmonic
        .zero] x
      + (12 * x ^ 2 + 12 * x) * i4RayWord [.harmonic .one, .harmonic .zero, .harmonic .zero]
        x
      + (-24 * x ^ 2 - 24 * x) * i4RayWord [.harmonic .one, .harmonic .zero, .harmonic
        .negOne] x
      + (18 * x ^ 3 + 18 * x ^ 2 - 18 * x - 18) * i4RayWord [.harmonic .negOne, .harmonic
        .zero] x
      + (-36 * x ^ 3 - 36 * x ^ 2 + 36 * x + 36) * i4RayWord [.harmonic .negOne, .harmonic
        .negOne] x := by
  simp only [i4_p1_ray_numerator_00 hx, i4_p1_ray_numerator_01 hx, i4_p1_ray_numerator_02
    hx, i4_p1_ray_numerator_03 hx, i4_p1_ray_numerator_04 hx, i4_p1_ray_numerator_05 hx,
    i4_p1_ray_numerator_06 hx, i4_p1_ray_numerator_07 hx, i4_p1_ray_numerator_08 hx,
    i4_p1_ray_numerator_09 hx, i4_p1_ray_numerator_10 hx, i4_p1_ray_numerator_11 hx,
    i4_p1_ray_numerator_12 hx, i4_p1_ray_numerator_13 hx, i4_p1_ray_numerator_14 hx,
    i4_p1_ray_numerator_15 hx]
  ring

theorem i4_p1_closed_mapped_ray_eq_hpl {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4P1ClosedMappedRay x = i4P1HPLDensity x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx.2.ne
  rw [i4P1ClosedMappedRay, div_eq_iff (mul_ne_zero
    (mul_ne_zero (by norm_num : (6 : ℝ) ≠ 0) (pow_ne_zero _ hx0)) hx1),
    i4_p1_ray_total_numerator hx, i4P1HPLDensity]
  simp only [← i4_ray_word_harmonic, List.map_cons, List.map_nil]
  field_simp [hx0, hx1]
  ring

end QED.ThreeLoopE

end
