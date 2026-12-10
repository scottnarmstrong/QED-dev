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

/-- Physical root factors of rational leaf 49. -/
theorem i4_p2_leaf_factor_048 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (p - z) / (p - 1) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (1) [(1, .left), (-1, .one)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]

/-- Physical root factors of rational leaf 50. -/
theorem i4_p2_leaf_factor_049 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (p - z) / (z * (p - 1)) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) ((1) / (z)) [(1, .left), (-1, .one)] p :=
        by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]

/-- Physical root factors of rational leaf 51. -/
theorem i4_p2_leaf_factor_050 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (p - z) / (p) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (1) [(-1, .zero), (1, .left)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]

/-- Physical root factors of rational leaf 52. -/
theorem i4_p2_leaf_factor_051 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (p - z) / (z) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) ((1) / (z)) [(1, .left)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]

/-- Physical root factors of rational leaf 53. -/
theorem i4_p2_leaf_factor_052 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (-p - z + 1) / ((p - 1) * (z - 1)) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) ((-1) / (z - 1)) [(1, .right), (-1, .one)]
        p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 54. -/
theorem i4_p2_leaf_factor_053 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (-p - z + 1) / (-p + z) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (1) [(-1, .left), (1, .right)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 55. -/
theorem i4_p2_leaf_factor_054 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (-p - z + 1) / (z - 1) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) ((-1) / (z - 1)) [(1, .right)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 56. -/
theorem i4_p2_leaf_factor_055 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (-p - z + 1) / ((z - 1) ^ 2) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) ((-1) / ((z - 1) ^ 2)) [(1, .right)] p :=
        by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 57. -/
theorem i4_p2_leaf_factor_056 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (-p - z + 1) / (p) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (-1) [(-1, .zero), (1, .right)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 58. -/
theorem i4_p2_leaf_factor_057 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (-p - z ^ 2 + z) / (-p + z) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (1) [(1, .prod), (-1, .left)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 59. -/
theorem i4_p2_leaf_factor_058 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (-p - z ^ 2 + z) / (p * (z - 1)) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) ((-1) / (z - 1)) [(-1, .zero), (1, .prod)]
        p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 60. -/
theorem i4_p2_leaf_factor_059 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    ((1 - p) * (2 * z - 1)) / (z * (-p + z)) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) ((2 * z - 1) / (z)) [(-1, .left), (1,
        .one)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 61. -/
theorem i4_p2_leaf_factor_060 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    ((1 - p) * (p + z ^ 2 - z)) / ((-p + z) * (p + z - 1)) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (1) [(1, .prod), (-1, .left), (-1, .right),
        (1, .one)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 62. -/
theorem i4_p2_leaf_factor_061 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    ((1 - p) * (z - 1)) / (p + z - 1) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (1 - z) [(-1, .right), (1, .one)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 63. -/
theorem i4_p2_leaf_factor_062 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (1 - p) / (-p + z) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (1) [(-1, .left), (1, .one)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 64. -/
theorem i4_p2_leaf_factor_063 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (1 - p) / (z) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) ((-1) / (z)) [(1, .one)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

end QED.ThreeLoopE

end
