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

/-- Physical root factors of rational leaf 65. -/
theorem i4_p2_leaf_factor_064 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (-(z - 1) ^ 2) / (p + z - 1) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (-(z - 1) ^ 2) [(-1, .right)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 66. -/
theorem i4_p2_leaf_factor_065 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (1 - z) / (p) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (1 - z) [(-1, .zero)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]

/-- Physical root factors of rational leaf 67. -/
theorem i4_p2_leaf_factor_066 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (-1) / (p - 1) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (-1) [(-1, .one)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]

/-- Physical root factors of rational leaf 68. -/
theorem i4_p2_leaf_factor_067 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (-p * (2 * z - 1)) / ((-p + z) * (z - 1)) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) ((2 * z - 1) / (z - 1)) [(1, .zero), (-1,
        .left)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 69. -/
theorem i4_p2_leaf_factor_068 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (-p * (z - 1)) / (p + z ^ 2 - z) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (1 - z) [(1, .zero), (-1, .prod)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 70. -/
theorem i4_p2_leaf_factor_069 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (-p ^ 2) / ((-p + z) * (p + z - 1)) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (1) [(2, .zero), (-1, .left), (-1, .right)]
        p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 71. -/
theorem i4_p2_leaf_factor_070 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (-p * z) / ((-p + z) * (z - 1)) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) ((z) / (z - 1)) [(1, .zero), (-1, .left)] p
        := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 72. -/
theorem i4_p2_leaf_factor_071 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (-p) / (-p + z) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (1) [(1, .zero), (-1, .left)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 73. -/
theorem i4_p2_leaf_factor_072 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (-p) / (z - 1) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) ((-1) / (z - 1)) [(1, .zero)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]

/-- Physical root factors of rational leaf 74. -/
theorem i4_p2_leaf_factor_073 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (-p) / (z * (z - 1)) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) ((-1) / (z * (z - 1))) [(1, .zero)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]

/-- Physical root factors of rational leaf 75. -/
theorem i4_p2_leaf_factor_074 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (-z * (p + z - 1)) / (p + z ^ 2 - z) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (-z) [(-1, .prod), (1, .right)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 76. -/
theorem i4_p2_leaf_factor_075 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (-z * (p + z - 1)) / (p * (z - 1)) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) ((-z) / (z - 1)) [(-1, .zero), (1, .right)]
        p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 77. -/
theorem i4_p2_leaf_factor_076 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (-z * (p - 1)) / (-p + z) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (z) [(-1, .left), (1, .one)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 78. -/
theorem i4_p2_leaf_factor_077 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (-z * (z - 1)) / (p) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (-z * (z - 1)) [(-1, .zero)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]

/-- Physical root factors of rational leaf 79. -/
theorem i4_p2_leaf_factor_078 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (-z) / (p - 1) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (-z) [(-1, .one)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]

/-- Physical root factors of rational leaf 80. -/
theorem i4_p2_leaf_factor_079 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    1 - p =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (-1) [(1, .one)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]

end QED.ThreeLoopE

end
