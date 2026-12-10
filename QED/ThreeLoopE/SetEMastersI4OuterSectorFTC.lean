/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterSectorGPL
public import QED.ThreeLoopE.SetEMastersI4OuterReciprocalFTC

/-!
# Set (e), master I₄: integrating over a physical reciprocal sector

The affine substitution converts a physical sector integral to
the unit chart. The final finite parts in that chart are the moving
endpoint words used in the ray differential.
-/

@[expose] public section

open Set Real MeasureTheory

namespace QED.ThreeLoopE

theorem i4_outer_sector_gpl_eq_reciprocal (j : I4ReciprocalSector)
    {z : ℝ} (hz : z ∈ Ioo 0 (1 / 2)) (w : List I4OuterRoot) :
    i4OuterSectorGPL j w z =
      i4ReciprocalEndpointWord (I4OuterRoot.value z) j.start j.finish w := by
  have ha := i4_outer_sector_start_chart j z
  have hb := i4_outer_sector_finish_chart j hz
  have hn := (sub_pos.mpr (i4_outer_sector_start_lt_finish j hz)).ne'
  rw [i4OuterSectorGPL, i4_outer_moving_endpoint_eq_reciprocal ha hb]
  have hC (a b : I4OuterRoot) (hab : a ≠ b) (e : I4OuterRoot) :
      i4ReciprocalCoordinate (j.chart z) a b e =
        i4ReciprocalCoordinate (I4OuterRoot.value z) a b e := by
    have hne := sub_ne_zero.mpr ((i4_outer_half_root_injective hz).ne hab.symm)
    simp only [I4ReciprocalSector.chart, i4ReciprocalCoordinate]
    field_simp [hn, hne]
    ring
  have hab : j.start ≠ j.finish :=
    fun h => (i4_outer_sector_start_lt_finish j hz).ne (congrArg (I4OuterRoot.value z) h)
  simp only [i4ReciprocalEndpointWord]
  congr 1
  · funext u t
    simp only [i4ReciprocalWord]
    congr 1
    funext e x
    simp only [i4ReciprocalKernel, hC _ _ hab]
  · funext u t
    simp only [i4ReciprocalWord]
    congr 1
    funext e x
    simp only [i4ReciprocalKernel, hC _ _ hab.symm]

theorem i4_outer_affine_interval_integrable {a b : ℝ} (hab : a ≠ b)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t => (b - a) * f (a + (b - a) * t)) volume 0 1 := by
  simpa only [sub_self, zero_div, div_self (sub_ne_zero.mpr hab.symm)] using
    ((hf.comp_add_left a).comp_mul_left (c := b - a)).const_mul (b - a)

theorem i4_outer_affine_interval_integral {a b : ℝ} {f : ℝ → ℝ} :
    (∫ t in (0 : ℝ)..1, (b - a) * f (a + (b - a) * t)) = ∫ p in a..b, f p := by
  rw [intervalIntegral.integral_const_mul,
    ← smul_eq_mul, intervalIntegral.smul_integral_comp_add_mul]
  simp

theorem i4_outer_sector_weighted_integral (j : I4ReciprocalSector)
    {z : ℝ} (hz : z ∈ Ioo 0 (1 / 2)) (u : List ((ℝ → ℝ) × List I4OuterRoot))
    (h0 : ∀ q ∈ u, DifferentiableAt ℝ q.1 0)
    (h1 : ∀ q ∈ u, DifferentiableAt ℝ q.1 1)
    {f : ℝ → ℝ}
    (hi : IntervalIntegrable f volume (j.start.value z) (j.finish.value z))
    (hD : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (i4ReciprocalWeightedValue (I4OuterRoot.value z) j.start j.finish u)
        ((j.finish.value z - j.start.value z) *
          f (j.start.value z + (j.finish.value z - j.start.value z) * t)) t) :
    (∫ p in (j.start.value z)..(j.finish.value z), f p) =
      (u.map fun q => q.1 1 * i4OuterSectorGPL j q.2 z).sum - i4ReciprocalWeightedLeft u := by
  have hab := i4_outer_sector_start_lt_finish j hz
  have hab' : j.start ≠ j.finish :=
    fun h => hab.ne (congrArg (I4OuterRoot.value z) h)
  rw [← i4_outer_affine_interval_integral]
  rw [i4_reciprocal_weighted_integral (i4_outer_half_root_injective hz) hab'
    (i4_outer_sector_chart_avoids j hz) u h0 h1 (i4_outer_affine_interval_integrable hab.ne hi) hD]
  simp only [i4ReciprocalWeightedRight, i4_outer_sector_gpl_eq_reciprocal j hz]

end QED.ThreeLoopE

end
