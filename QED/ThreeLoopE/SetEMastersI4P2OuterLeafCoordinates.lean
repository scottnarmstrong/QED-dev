/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2OuterLeafGeometry
public import QED.ThreeLoopE.SetEMastersI4OuterReciprocalPhysicalValues

/-!
# Set (e), master I₄: sector word values at a physical scale

Every point of a scale interval has a unit chart coordinate.
The factored polylogarithm formulas therefore apply directly
to that physical point.
-/

@[expose] public section

open Set Real

namespace QED.ThreeLoopE

/-- Coordinate of a physical point in one of the four scale intervals. -/
noncomputable def I4ReciprocalSector.point (j : I4ReciprocalSector) (z p : ℝ) : ℝ :=
  (p - j.start.value z) / (j.finish.value z - j.start.value z)

theorem i4_outer_sector_point_mem (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    j.point z p ∈ Ioo 0 1 := by
  have hL := sub_pos.mpr (i4_outer_sector_start_lt_finish j hz)
  exact ⟨div_pos (sub_pos.mpr hp.1) hL, (div_lt_one₀ hL).mpr (sub_lt_sub_right hp.2 _)⟩

theorem i4_outer_sector_point_back (j : I4ReciprocalSector) {z : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (p : ℝ) :
    j.start.value z + (j.finish.value z - j.start.value z) * j.point z p = p := by
  have hL := (sub_pos.mpr (i4_outer_sector_start_lt_finish j hz)).ne'
  rw [I4ReciprocalSector.point, ← mul_div_assoc, mul_div_cancel_left₀ _ hL]
  ring

/-- Word sum for a physical logarithm argument in a scale interval. -/
noncomputable def i4P2PhysicalLogWords (j : I4ReciprocalSector) (z C : ℝ)
    (u : List (ℤ × I4OuterRoot)) : I4ReciprocalSum I4OuterRoot :=
  let r := I4OuterRoot.value z
  i4ReciprocalLogSum r j.start j.finish (i4ReciprocalChartLead r j.start j.finish C u) u

/-- Word sum for a physical dilogarithm argument in a scale interval. -/
noncomputable def i4P2PhysicalDilogWords (j : I4ReciprocalSector) (z C D : ℝ)
    (u v : List (ℤ × I4OuterRoot)) : I4ReciprocalSum I4OuterRoot :=
  let r := I4OuterRoot.value z
  i4ReciprocalDilogSum r j.start j.finish
    (i4ReciprocalChartLead r j.start j.finish C u)
    (i4ReciprocalChartLead r j.start j.finish D v) u v

/-- Word sum for a physical trilogarithm argument in a scale interval. -/
noncomputable def i4P2PhysicalTrilogWords (j : I4ReciprocalSector) (z C D : ℝ)
    (u v : List (ℤ × I4OuterRoot)) : I4ReciprocalSum I4OuterRoot :=
  let r := I4OuterRoot.value z
  i4ReciprocalTrilogSum r j.start j.finish
    (i4ReciprocalChartLead r j.start j.finish C u)
    (i4ReciprocalChartLead r j.start j.finish D v) u v

theorem i4_p2_physical_log_words_eq (j : I4ReciprocalSector) {z p C : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z))
    (hC : C ≠ 0) (u : List (ℤ × I4OuterRoot)) :
    log (i4ReciprocalPhysicalFactor (I4OuterRoot.value z) C u p) =
      (i4P2PhysicalLogWords j z C u).value
        (I4OuterRoot.value z) j.start j.finish (j.point z p) := by
  have H := i4_reciprocal_physical_log_eq (i4_outer_half_root_injective hz)
    (i4_outer_sector_start_lt_finish j hz) (i4_outer_sector_chart_avoids j hz) hC u
    (i4_outer_sector_point_mem j hz hp)
  rwa [i4_outer_sector_point_back j hz] at H

theorem i4_p2_physical_dilog_words_eq (j : I4ReciprocalSector) {z p C D : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z))
    (hC : C ≠ 0) (hD : D ≠ 0) (u v : List (ℤ × I4OuterRoot))
    (hcomp : ∀ t ∈ Ioo (j.start.value z) (j.finish.value z),
      1 - i4ReciprocalPhysicalFactor (I4OuterRoot.value z) C u t =
        i4ReciprocalPhysicalFactor (I4OuterRoot.value z) D v t) :
    i4RealDilog (i4ReciprocalPhysicalFactor (I4OuterRoot.value z) C u p) =
      (i4P2PhysicalDilogWords j z C D u v).value
        (I4OuterRoot.value z) j.start j.finish (j.point z p) := by
  have H := i4_reciprocal_physical_dilog_eq (i4_outer_half_root_injective hz)
    (i4_outer_sector_start_lt_finish j hz) (i4_outer_sector_chart_avoids j hz) hC hD u v hcomp
    (i4_outer_sector_point_mem j hz hp)
  rwa [i4_outer_sector_point_back j hz] at H

theorem i4_p2_physical_trilog_words_eq (j : I4ReciprocalSector) {z p C D : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z))
    (hC : C ≠ 0) (hD : D ≠ 0) (u v : List (ℤ × I4OuterRoot))
    (hcomp : ∀ t ∈ Ioo (j.start.value z) (j.finish.value z),
      1 - i4ReciprocalPhysicalFactor (I4OuterRoot.value z) C u t =
        i4ReciprocalPhysicalFactor (I4OuterRoot.value z) D v t)
    (hpos : ∀ t ∈ Ioo (j.start.value z) (j.finish.value z),
      0 < i4ReciprocalPhysicalFactor (I4OuterRoot.value z) D v t) :
    i4Trilog (i4ReciprocalPhysicalFactor (I4OuterRoot.value z) C u p) =
      (i4P2PhysicalTrilogWords j z C D u v).value
        (I4OuterRoot.value z) j.start j.finish (j.point z p) := by
  have H := i4_reciprocal_physical_trilog_eq (i4_outer_half_root_injective hz)
    (i4_outer_sector_start_lt_finish j hz) (i4_outer_sector_chart_avoids j hz) hC hD u v hcomp hpos
    (i4_outer_sector_point_mem j hz hp)
  rwa [i4_outer_sector_point_back j hz] at H

end QED.ThreeLoopE

end
