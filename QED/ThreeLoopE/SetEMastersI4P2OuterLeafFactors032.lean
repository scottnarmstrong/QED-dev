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

/-- Physical root factors of rational leaf 33. -/
theorem i4_p2_leaf_factor_032 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    ((p - 1) * (z - 1)) / (p * z) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) ((z - 1) / (z)) [(-1, .zero), (1, .one)] p
        := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  all_goals field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]

/-- Physical root factors of rational leaf 34. -/
theorem i4_p2_leaf_factor_033 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (p - 1) / (p + z - 1) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (1) [(-1, .right), (1, .one)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  all_goals field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  all_goals ring

/-- Physical root factors of rational leaf 35. -/
theorem i4_p2_leaf_factor_034 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (p - 1) / (z - 1) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) ((1) / (z - 1)) [(1, .one)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  all_goals field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]

/-- Physical root factors of rational leaf 36. -/
theorem i4_p2_leaf_factor_035 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    ((z - 1) * (p + z - 1)) / (z * (-p + z)) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) ((1 - z) / (z)) [(-1, .left), (1, .right)]
        p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  all_goals field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  all_goals ring

/-- Physical root factors of rational leaf 37. -/
theorem i4_p2_leaf_factor_036 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    ((z - 1) ^ 2) / (p + z ^ 2 - z) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) ((z - 1) ^ 2) [(-1, .prod)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  all_goals field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  all_goals ring

/-- Physical root factors of rational leaf 38. -/
theorem i4_p2_leaf_factor_037 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (z - 1) / (-p + z) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (1 - z) [(-1, .left)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  all_goals field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  all_goals ring

/-- Physical root factors of rational leaf 39. -/
theorem i4_p2_leaf_factor_038 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (z - 1) / (p + z - 1) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (z - 1) [(-1, .right)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  all_goals field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  all_goals ring

/-- Physical root factors of rational leaf 40. -/
theorem i4_p2_leaf_factor_039 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (z - 1) / (p - 1) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (z - 1) [(-1, .one)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  all_goals field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]

/-- Physical root factors of rational leaf 41. -/
theorem i4_p2_leaf_factor_040 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    ((p - z) * (p + z - 1)) / ((p - 1) * (p + z ^ 2 - z)) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (1) [(-1, .prod), (1, .left), (1, .right),
        (-1, .one)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  all_goals field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  all_goals ring

/-- Physical root factors of rational leaf 42. -/
theorem i4_p2_leaf_factor_041 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    ((p - z) * (p + z - 1)) / (p + z ^ 2 - z) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (1) [(-1, .prod), (1, .left), (1, .right)]
        p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  all_goals field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  all_goals ring

/-- Physical root factors of rational leaf 43. -/
theorem i4_p2_leaf_factor_042 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    ((p - z) * (p + z - 1)) / (p * (p - 1)) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (1) [(-1, .zero), (1, .left), (1, .right),
        (-1, .one)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  all_goals field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  all_goals ring

/-- Physical root factors of rational leaf 44. -/
theorem i4_p2_leaf_factor_043 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    ((p - z) * (p + z - 1)) / (p ^ 2) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (1) [(-2, .zero), (1, .left), (1, .right)]
        p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  all_goals field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  all_goals ring

/-- Physical root factors of rational leaf 45. -/
theorem i4_p2_leaf_factor_044 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    ((p - z) * (z - 1)) / (p + z ^ 2 - z) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (z - 1) [(-1, .prod), (1, .left)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  all_goals field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  all_goals ring

/-- Physical root factors of rational leaf 46. -/
theorem i4_p2_leaf_factor_045 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    ((p - z) * (z - 1)) / (p * z) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) ((z - 1) / (z)) [(-1, .zero), (1, .left)] p
        := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  all_goals field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]

/-- Physical root factors of rational leaf 47. -/
theorem i4_p2_leaf_factor_046 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (p - z) / (p + z - 1) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (1) [(1, .left), (-1, .right)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  all_goals field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  all_goals ring

/-- Physical root factors of rational leaf 48. -/
theorem i4_p2_leaf_factor_047 (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    (p - z) / (p + z ^ 2 - z) =
      i4ReciprocalPhysicalFactor (I4OuterRoot.value z) (1) [(-1, .prod), (1, .left)] p := by
  obtain ⟨hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK⟩ :=
    i4_p2_leaf_denominator_facts j hz hp
  norm_num [i4ReciprocalPhysicalFactor, i4OuterFactor, I4OuterRoot.value, zpow_neg]
  all_goals field_simp [hz0, hz1, hz2, hp0, hp1, hpz, hpc, hpK, hL, hR, hK]
  all_goals ring

end QED.ThreeLoopE

end
