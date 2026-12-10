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

/-- Physical root factors of rational leaf 17. -/
theorem i4_p2_leaf_factor_016 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (p + z - 1) / (p * z) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) ((1) / (z)) [(-1, .zero), (1, .right)] p :=
        by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 18. -/
theorem i4_p2_leaf_factor_017 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (p + z - 1) / (z - 1) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) ((1) / (z - 1)) [(1, .right)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 19. -/
theorem i4_p2_leaf_factor_018 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (p + z - 1) / (p) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (1) [(-1, .zero), (1, .right)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 20. -/
theorem i4_p2_leaf_factor_019 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (p + z - 1) / (z) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) ((1) / (z)) [(1, .right)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 21. -/
theorem i4_p2_leaf_factor_020 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (p + z ^ 2 - z) / ((-p + z) * (p + z - 1)) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (-1) [(1, .prod), (-1, .left), (-1,
        .right)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 22. -/
theorem i4_p2_leaf_factor_021 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (p + z ^ 2 - z) / ((-p + z) * (z - 1)) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) ((-1) / (z - 1)) [(1, .prod), (-1, .left)]
        p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 23. -/
theorem i4_p2_leaf_factor_022 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (p + z ^ 2 - z) / (p + z - 1) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (1) [(1, .prod), (-1, .right)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 24. -/
theorem i4_p2_leaf_factor_023 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (p + z ^ 2 - z) / (p * z) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) ((1) / (z)) [(-1, .zero), (1, .prod)] p :=
        by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 25. -/
theorem i4_p2_leaf_factor_024 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (p + z ^ 2 - z) / ((z - 1) ^ 2) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) ((1) / ((z - 1) ^ 2)) [(1, .prod)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 26. -/
theorem i4_p2_leaf_factor_025 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (p + z ^ 2 - z) / (z * (p + z - 1)) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) ((1) / (z)) [(1, .prod), (-1, .right)] p :=
        by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 27. -/
theorem i4_p2_leaf_factor_026 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (p + z ^ 2 - z) / (z * (z - 1)) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) ((1) / (z * (z - 1))) [(1, .prod)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 28. -/
theorem i4_p2_leaf_factor_027 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (p + z ^ 2 - z) / (p) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (1) [(-1, .zero), (1, .prod)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 29. -/
theorem i4_p2_leaf_factor_028 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (p + z ^ 2 - z) / (p ^ 2) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (1) [(-2, .zero), (1, .prod)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 30. -/
theorem i4_p2_leaf_factor_029 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (p + z ^ 2 - z) / (z ^ 2) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) ((1) / (z ^ 2)) [(1, .prod)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 31. -/
theorem i4_p2_leaf_factor_030 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    ((p - 1) * (2 * z - 1)) / ((z - 1) * (p + z - 1)) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) ((2 * z - 1) / (z - 1)) [(-1, .right), (1,
        .one)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

/-- Physical root factors of rational leaf 32. -/
theorem i4_p2_leaf_factor_031 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    ((p - 1) * (p + z ^ 2 - z)) / (p * z * (z - 1)) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) ((1) / (z * (z - 1))) [(-1, .zero), (1,
        .prod), (1, .one)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  ring

end QED.ThreeLoopE

end
