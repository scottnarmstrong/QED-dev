/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2OuterLeafGeometry

/-!
# Set (e), master I₄: physical factors of quadratic scale arguments

The factorizations use the five ordered roots of the reciprocal
scale intervals.
-/

@[expose] public section

open Set Real

namespace QED.ThreeLoopE

/-- Physical root factors of rational leaf 1. -/
theorem i4_p2_leaf_factor_000 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    ((-p + z) * (p + z - 1)) / (p + z ^ 2 - z) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (-1) [(-1, .prod), (1, .left), (1, .right)]
        p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 2. -/
theorem i4_p2_leaf_factor_001 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    ((-p + z) * (p + z - 1)) / (p * z * (z - 1)) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) ((-1) / (z * (z - 1))) [(-1, .zero), (1,
        .left), (1, .right)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 3. -/
theorem i4_p2_leaf_factor_002 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    ((-p + z) * (p + z - 1)) / (z * (z - 1)) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) ((-1) / (z * (z - 1))) [(1, .left), (1,
        .right)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 4. -/
theorem i4_p2_leaf_factor_003 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    ((-p + z) * (p + z - 1)) / (p ^ 2) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (-1) [(-2, .zero), (1, .left), (1, .right)]
        p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 5. -/
theorem i4_p2_leaf_factor_004 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    ((-p + z) * (z - 1)) / (p + z ^ 2 - z) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (1 - z) [(-1, .prod), (1, .left)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 6. -/
theorem i4_p2_leaf_factor_005 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    ((-p + z) * (z - 1)) / (p * z) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) ((1 - z) / (z)) [(-1, .zero), (1, .left)] p
        := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 7. -/
theorem i4_p2_leaf_factor_006 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    ((-p + z) * (z - 1)) / (z * (p + z - 1)) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) ((1 - z) / (z)) [(1, .left), (-1, .right)]
        p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 8. -/
theorem i4_p2_leaf_factor_007 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (-p + z) / (p * (z - 1)) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) ((-1) / (z - 1)) [(-1, .zero), (1, .left)]
        p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 9. -/
theorem i4_p2_leaf_factor_008 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (-p + z) / (z - 1) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) ((-1) / (z - 1)) [(1, .left)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 10. -/
theorem i4_p2_leaf_factor_009 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (-p + z) / (p) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (-1) [(-1, .zero), (1, .left)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 11. -/
theorem i4_p2_leaf_factor_010 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (-p + z) / (z) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) ((-1) / (z)) [(1, .left)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 12. -/
theorem i4_p2_leaf_factor_011 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (-p + z) / (z ^ 2) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) ((-1) / (z ^ 2)) [(1, .left)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 13. -/
theorem i4_p2_leaf_factor_012 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (2 * z - 1) / (-p + z) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (1 - 2 * z) [(-1, .left)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 14. -/
theorem i4_p2_leaf_factor_013 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (2 * z - 1) / (p + z - 1) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (2 * z - 1) [(-1, .right)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 15. -/
theorem i4_p2_leaf_factor_014 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (p + z - 1) / (p + z ^ 2 - z) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (1) [(-1, .prod), (1, .right)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 16. -/
theorem i4_p2_leaf_factor_015 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (p + z - 1) / (p - 1) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (1) [(1, .right), (-1, .one)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

end QED.ThreeLoopE

end
