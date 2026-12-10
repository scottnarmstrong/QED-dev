/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2OuterFibers
public import QED.ThreeLoopE.SetEMastersI4OuterSectorFTC

/-!
# Set (e), master I₄: the four integrals of a quadratic fiber

The root order partitions almost every quadratic fiber into four
interval-integrable pieces with the normalized reciprocal coordinates.
-/

@[expose] public section

open Set Real Filter MeasureTheory

namespace QED.ThreeLoopE

theorem i4_p2_outer_sector_integrable (j : I4ReciprocalSector)
    {z : ℝ} (hz : z ∈ Ioo 0 (1 / 2)) (h : IntegrableOn (i4P2ScaleClosed z) (Ioo 0 1)) :
    IntervalIntegrable (i4P2ScaleClosed z) volume (j.start.value z) (j.finish.value z) := by
  obtain ⟨h0, h1, h2, h3⟩ := i4_outer_half_root_chain hz
  have ha : 0 ≤ j.start.value z := by
    cases j <;> simp only [I4ReciprocalSector.start, I4OuterRoot.value]
    · exact le_rfl
    · exact h0.le
    · exact hz.1.le
    · exact (hz.1.trans h2).le
  have hb : j.finish.value z ≤ 1 := by
    cases j <;> simp only [I4ReciprocalSector.finish, I4OuterRoot.value]
    · exact (h1.trans (h2.trans h3)).le
    · exact (h2.trans h3).le
    · exact h3.le
    · exact le_rfl
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le
    (i4_outer_sector_start_lt_finish j hz).le).mpr (h.mono_set (Ioo_subset_Ioo ha hb))

theorem i4_p2_outer_sector_integral (z : ℝ) (hz : z ∈ Ioo 0 (1 / 2))
    (h : IntegrableOn (i4P2ScaleClosed z) (Ioo 0 1)) :
    (∫ p in Ioo (0 : ℝ) 1, i4P2ScaleClosed z p) =
      ([I4ReciprocalSector.zeroProd, .prodLeft, .leftRight, .rightOne].map fun j =>
        ∫ p in (j.start.value z)..(j.finish.value z), i4P2ScaleClosed z p).sum := by
  have h0 := i4_p2_outer_sector_integrable .zeroProd hz h
  have h1 := i4_p2_outer_sector_integrable .prodLeft hz h
  have h2 := i4_p2_outer_sector_integrable .leftRight hz h
  have h3 := i4_p2_outer_sector_integrable .rightOne hz h
  simp only [I4ReciprocalSector.start, I4ReciprocalSector.finish, I4OuterRoot.value] at h0 h1 h2 h3
  have h01 := h0.trans h1
  have h012 := h01.trans h2
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  rw [← intervalIntegral.integral_add_adjacent_intervals h012 h3,
    ← intervalIntegral.integral_add_adjacent_intervals h01 h2,
    ← intervalIntegral.integral_add_adjacent_intervals h0 h1]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    I4ReciprocalSector.start, I4ReciprocalSector.finish, I4OuterRoot.value, add_assoc]

end QED.ThreeLoopE

end
