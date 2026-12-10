/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterSectorGPL
public import QED.ThreeLoopE.SetEMastersI4OuterReciprocalPhysical

/-!
# Set (e), master I₄: denominators in the physical sector leaves

On each open sector, all five affine factors are nonzero. The
nonzero differences of ray roots control the leading coefficients
of the rational polylogarithm arguments.
-/

@[expose] public section

open Set Real

namespace QED.ThreeLoopE

theorem i4_outer_sector_point_ne_root (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z))
    (e : I4OuterRoot) : p - e.value z ≠ 0 := by
  intro h
  exact i4_outer_sector_root_avoids j hz e (sub_eq_zero.mp h ▸ hp)

theorem i4_outer_sector_point_mem_unit (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    p ∈ Ioo 0 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := i4_outer_half_root_chain hz
  cases j <;> simp only [I4ReciprocalSector.start, I4ReciprocalSector.finish,
    I4OuterRoot.value] at hp
  · exact ⟨hp.1, hp.2.trans (h1.trans (h2.trans h3))⟩
  · exact ⟨h0.trans hp.1, hp.2.trans (h2.trans h3)⟩
  · exact ⟨hz.1.trans hp.1, hp.2.trans h3⟩
  · exact ⟨(hz.1.trans h2).trans hp.1, hp.2⟩

theorem i4_p2_leaf_denominator_facts (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    z ≠ 0 ∧ z - 1 ≠ 0 ∧ 2 * z - 1 ≠ 0 ∧
      p ≠ 0 ∧ p - 1 ≠ 0 ∧ -p + z ≠ 0 ∧ p + z - 1 ≠ 0 ∧ p + z ^ 2 - z ≠ 0 ∧
      p - z ≠ 0 ∧ p - (1 - z) ≠ 0 ∧ p - z * (1 - z) ≠ 0 := by
  have hU := i4_outer_sector_point_mem_unit j hz hp
  have hL := i4_outer_sector_point_ne_root j hz hp .left
  have hR := i4_outer_sector_point_ne_root j hz hp .right
  have hK := i4_outer_sector_point_ne_root j hz hp .prod
  simp only [I4OuterRoot.value] at hL hR hK
  exact ⟨hz.1.ne', ne_of_lt (by linarith [hz.2]), ne_of_lt (by linarith [hz.2]),
    hU.1.ne', sub_ne_zero.mpr hU.2.ne,
    fun h => hL (by linarith), fun h => hR (by linarith),
    fun h => hK (by linear_combination h), hL, hR, hK⟩

end QED.ThreeLoopE

end
