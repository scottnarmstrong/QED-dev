/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterSectorSingle
public import QED.ThreeLoopE.SetEMastersI4OuterSectorGapLog
import QED.ThreeLoopE.SetEMastersI4P1OuterFiniteAnalytic

/-!
# Set (e), master I₄: initial finite parts of the single-letter sector words

Endpoint letters have zero finite value in the unit chart.
For each remaining letter the two physical gap logarithms
have zero constant term in their expansions at the lower ray.
-/

@[expose] public section

open Set Real Filter Topology Polynomial

namespace QED.ThreeLoopE

theorem i4_outer_sector_gpl_single_physical (j : I4ReciprocalSector)
    {z : ℝ} (hz : z ∈ Ioo 0 (1 / 2)) {e : I4OuterRoot}
    (ha : e ≠ j.start) (hb : e ≠ j.finish) :
    i4OuterSectorGPL j [e] z =
      log (j.finish.value z - e.value z) - log (e.value z - j.start.value z) := by
  have hL := (sub_pos.mpr (i4_outer_sector_start_lt_finish j hz)).ne'
  have hinj := i4_outer_half_root_injective hz
  have hA := sub_ne_zero.mpr (hinj.ne ha)
  have hB := sub_ne_zero.mpr (hinj.ne hb.symm)
  have hE : 1 - j.chart z e =
      (j.finish.value z - e.value z) / (j.finish.value z - j.start.value z) := by
    simp only [I4ReciprocalSector.chart, i4ReciprocalCoordinate]
    field_simp [hL]
    ring
  rw [i4_outer_sector_gpl_single_eq_log j hz, hE, I4ReciprocalSector.chart,
    i4ReciprocalCoordinate, log_div hB hL, log_div hA hL]
  ring

theorem i4_outer_sector_gpl_single_at_zero (j : I4ReciprocalSector) (e : I4OuterRoot) :
    ∃ P : Polynomial ℝ, P.coeff 0 = 0 ∧
      I4OuterLogExpansion (𝓝[>] 0) (i4OuterSectorGPL j [e]) P := by
  have hb : (0 : ℝ) < 1 / 2 := by norm_num
  by_cases ha : e = j.start
  · subst e
    refine ⟨0, coeff_zero 0, i4_outer_log_expansion_congr
      (by simpa only [map_zero] using i4_outer_log_expansion_const (𝓝[>] 0) 0) ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hb] with z hz
    simp only [i4_outer_sector_gpl_single_eq_log j hz, i4_outer_sector_start_chart, sub_zero,
      log_one, log_zero, sub_self]
  by_cases hc : e = j.finish
  · subst e
    refine ⟨0, coeff_zero 0, i4_outer_log_expansion_congr
      (by simpa only [map_zero] using i4_outer_log_expansion_const (𝓝[>] 0) 0) ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hb] with z hz
    simp only [i4_outer_sector_gpl_single_eq_log j hz, i4_outer_sector_finish_chart j hz,
      sub_self, log_one, log_zero]
  obtain ⟨P, hP, hF⟩ := i4_outer_gap_log_expansion j.finish e
  obtain ⟨Q, hQ, hG⟩ := i4_outer_gap_log_expansion e j.start
  refine ⟨P - Q, by rw [coeff_sub, hP, hQ, sub_zero],
    i4_outer_log_expansion_congr (i4_outer_log_expansion_sub hF hG) ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hb] with z hz
  exact (i4_outer_sector_gpl_single_physical j hz ha hc).symm

end QED.ThreeLoopE

end
