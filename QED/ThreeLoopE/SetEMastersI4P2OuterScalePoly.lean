/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2OuterSectionBounds
import QED.Polylog.Basic

/-!
# Set (e), master I₄: polynomial part of the quadratic scale kernel

The square of the affine logarithmic offset expands into its six
single-denominator moments. In the first two sectors, the section
moments take their full-unit-interval values.
-/

@[expose] public section

open Set Real QED.Polylog

namespace QED.ThreeLoopE

theorem i4_p2_outer_scale_poly_explicit (z p a : ℝ) :
    let C := 2 * log (z * (1 - z) / p) + 4
    let V := i4ScaleInvValue a
    let B := 2 * i4ScaleLogValue a + i4ScaleMixedValue a p
    i4P2ScalePolyValue z p a =
      i4ScaleWidth z p * ((C ^ 2 + 16) * V + 2 * C * B +
        4 * i4ScaleSqValue a + 4 * i4ScaleSqMixedValue a p + i4ScaleSqAffineValue a p p) -
        2 * i4ScaleJ z p * (C * V + B) + i4ScaleJ₂ z p * V := by
  simp only [i4P2ScalePolyValue, i4ScaleBForm, i4ScaleLinProdValue, i4ScaleLogPairValue,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

private theorem i4_p2_section_unit_moments :
    i4P2SectionLog 0 1 = -2 ∧ i4P2SectionLogSq 0 1 = 8 - π ^ 2 / 3 := by
  constructor
  · norm_num [i4P2SectionLog, i4P2LogPrim, log_zero, log_one]
  · norm_num [i4P2SectionLogSq, i4P2LogSqPrim, i4P2ReflectedMixedPrim, log_zero,
      log_one, Li₂_zero, Li₂_one]
    ring

theorem i4_p2_outer_low_section_moments (j : I4ReciprocalSector)
    (hj : j = .zeroProd ∨ j = .prodLeft) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    i4ScaleWidth z p = 1 ∧ i4ScaleJ z p = -2 ∧ i4ScaleJ₂ z p = 8 - π ^ 2 / 3 := by
  obtain ⟨hW, hJ, hQ⟩ := i4_p2_outer_section_moments j hz hp
  rcases hj with rfl | rfl <;>
    simp only [I4ReciprocalSector.sectionLower, I4ReciprocalSector.sectionUpper,
      sub_zero] at hW hJ hQ <;>
    exact ⟨hW, hJ.trans i4_p2_section_unit_moments.1, hQ.trans i4_p2_section_unit_moments.2⟩

end QED.ThreeLoopE

end
