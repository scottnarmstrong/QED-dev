/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterSectorGPL
public import QED.ThreeLoopE.SetEMastersI4OuterEscapingEndpoint
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Set (e), master I₄: degeneration of the two narrow sectors

On the intervals from the product root to the left root, and from
the right root to one, all non-endpoint roots escape in the unit
coordinate as the original ray parameter decreases to zero.
-/

@[expose] public section

open Set Real Filter Topology

namespace QED.ThreeLoopE

private theorem i4_narrow_sector_coordinate_bound (j : I4ReciprocalSector)
    (hj : j = .prodLeft ∨ j = .rightOne) {z : ℝ} (hz : z ∈ Ioo 0 (1 / 4))
    (e : I4OuterRoot) (ha : e ≠ j.start) (hb : e ≠ j.finish) :
    (1 / 2) * z⁻¹ ≤ |i4ReciprocalCoordinate (I4OuterRoot.value z) j.start j.finish e| := by
  obtain hj | hj := hj <;> subst j
  · have hL : z - z * (1 - z) = z ^ 2 := by ring
    change (1 / 2) * z⁻¹ ≤ |(e.value z - z * (1 - z)) / (z - z * (1 - z))|
    rw [hL, abs_div, abs_of_pos (sq_pos_of_pos hz.1)]
    apply (le_div_iff₀ (sq_pos_of_pos hz.1)).2
    rw [show (1 / 2 : ℝ) * z⁻¹ * z ^ 2 = z / 2 by field_simp [hz.1.ne']]
    have hz2 : z ^ 2 ≤ z / 4 := by nlinarith [mul_nonneg hz.1.le (sub_nonneg.mpr hz.2.le)]
    cases e with
    | zero =>
      apply le_trans _ (neg_le_abs _)
      simp only [I4OuterRoot.value]
      nlinarith [hz.1]
    | one =>
      apply le_trans _ (le_abs_self _)
      simp only [I4OuterRoot.value]
      nlinarith [sq_nonneg z, hz.2]
    | left => exact (hb rfl).elim
    | right =>
      apply le_trans _ (le_abs_self _)
      simp only [I4OuterRoot.value]
      nlinarith [sq_nonneg z, hz.2]
    | prod => exact (ha rfl).elim
  · change (1 / 2) * z⁻¹ ≤ |(e.value z - (1 - z)) / (1 - (1 - z))|
    rw [sub_sub_cancel, abs_div, abs_of_pos hz.1]
    apply (le_div_iff₀ hz.1).2
    rw [mul_assoc, inv_mul_cancel₀ hz.1.ne', mul_one]
    cases e with
    | zero =>
      apply le_trans _ (neg_le_abs _)
      simp only [I4OuterRoot.value]
      linarith [hz.2]
    | one => exact (hb rfl).elim
    | left =>
      apply le_trans _ (neg_le_abs _)
      simp only [I4OuterRoot.value]
      linarith [hz.2]
    | right => exact (ha rfl).elim
    | prod =>
      apply le_trans _ (neg_le_abs _)
      simp only [I4OuterRoot.value]
      nlinarith [sq_nonneg z, hz.2]

theorem i4_outer_narrow_sector_gpl_tendsto (j : I4ReciprocalSector)
    (hj : j = .prodLeft ∨ j = .rightOne) (w : List I4OuterRoot) :
    Tendsto (i4OuterSectorGPL j w) (𝓝[>] 0) (𝓝 (i4OuterTwoRootEndpoint j.start j.finish w)) := by
  have hab : j.start ≠ j.finish := by cases j <;> decide
  have hI : Ioo (0 : ℝ) (1 / 4) ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT (by norm_num)
  have hinj : ∀ᶠ u in 𝓝[>] (0 : ℝ), Function.Injective (I4OuterRoot.value u) :=
    Filter.Eventually.mono hI fun _ hu => i4_outer_half_root_injective
      (Ioo_subset_Ioo le_rfl (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) hu)
  have hInv : Tendsto (fun u : ℝ => (1 / 2) * u⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num)
  have hFar : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ e ≠ j.start, e ≠ j.finish →
      (3 : ℝ) ≤ |i4ReciprocalCoordinate (I4OuterRoot.value u) j.start j.finish e| := by
    filter_upwards [hI, hInv.eventually_ge_atTop 3] with u hu hU e ha hb
    exact hU.trans (i4_narrow_sector_coordinate_bound j hj hu e ha hb)
  have hEscape (e : I4OuterRoot) (ha : e ≠ j.start) (hb : e ≠ j.finish) :
      Tendsto (fun u => |i4ReciprocalCoordinate (I4OuterRoot.value u) j.start j.finish e|)
        (𝓝[>] 0) atTop :=
    tendsto_atTop_mono' _ (Filter.Eventually.mono hI fun _ hu =>
      i4_narrow_sector_coordinate_bound j hj hu e ha hb) hInv
  refine (i4_reciprocal_endpoint_tendsto_two_root hab hinj hFar hEscape w).congr' ?_
  filter_upwards [hI] with z hz
  have hz' := Ioo_subset_Ioo le_rfl (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) hz
  have hStart := i4_outer_sector_start_chart j z
  have hFinish := i4_outer_sector_finish_chart j hz'
  have hNorm : i4ReciprocalCoordinate (j.chart z) j.start j.finish =
      i4ReciprocalCoordinate (I4OuterRoot.value z) j.start j.finish := by
    funext e
    nth_rw 1 [i4ReciprocalCoordinate]
    rw [hStart, hFinish, sub_zero, sub_zero, div_one]
    rfl
  have hRev : i4ReciprocalCoordinate (j.chart z) j.finish j.start =
      i4ReciprocalCoordinate (I4OuterRoot.value z) j.finish j.start := by
    funext e
    rw [i4_reciprocal_coordinate_reverse (i4_outer_sector_chart_injective j hz') hab,
      i4_reciprocal_coordinate_reverse (i4_outer_half_root_injective hz') hab, hNorm]
  rw [i4OuterSectorGPL, i4_outer_moving_endpoint_eq_reciprocal hStart hFinish,
    i4ReciprocalEndpointWord, i4ReciprocalEndpointWord, i4ReciprocalWord,
    i4ReciprocalWord, i4ReciprocalWord, i4ReciprocalWord]
  unfold i4ReciprocalKernel
  rw [hNorm, hRev]

end QED.ThreeLoopE

end
