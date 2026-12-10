/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2OuterLeafGeometry
public import QED.ThreeLoopE.SetEMastersI4P2ScaleValues

/-!
# Set (e), master I₄: endpoints of the bounded scale section

The inequalities between the physical scale and the two linear
roots determine which expressions occur in the bounded log moments.
-/

@[expose] public section

open Set Real

namespace QED.ThreeLoopE

/-- Lower section endpoint on an open reciprocal sector. -/
noncomputable def I4ReciprocalSector.sectionLower (j : I4ReciprocalSector) (z p : ℝ) : ℝ :=
  match j with
  | .rightOne => 1 - (1 - z) / p
  | _ => 0

/-- Upper section endpoint on an open reciprocal sector. -/
noncomputable def I4ReciprocalSector.sectionUpper (j : I4ReciprocalSector) (z p : ℝ) : ℝ :=
  match j with
  | .zeroProd | .prodLeft => 1
  | .leftRight | .rightOne => z / p

theorem i4_p2_outer_section_bounds (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    max 0 (1 - (1 - z) / p) = j.sectionLower z p ∧
      min 1 (z / p) = j.sectionUpper z p := by
  have hp0 := (i4_outer_sector_point_mem_unit j hz hp).1
  obtain ⟨_, h1, h2, _⟩ := i4_outer_half_root_chain hz
  have hL (h : p ≤ 1 - z) : max 0 (1 - (1 - z) / p) = 0 :=
    max_eq_left (sub_nonpos.mpr ((one_le_div₀ hp0).mpr h))
  have hR (h : 1 - z ≤ p) : max 0 (1 - (1 - z) / p) = 1 - (1 - z) / p :=
    max_eq_right (sub_nonneg.mpr ((div_le_one₀ hp0).mpr h))
  have hU (h : p ≤ z) : min 1 (z / p) = 1 := min_eq_left ((one_le_div₀ hp0).mpr h)
  have hV (h : z ≤ p) : min 1 (z / p) = z / p := min_eq_right ((div_le_one₀ hp0).mpr h)
  cases j <;> simp only [I4ReciprocalSector.start, I4ReciprocalSector.finish,
    I4OuterRoot.value] at hp
  · exact ⟨hL (hp.2.trans (h1.trans h2)).le, hU (hp.2.trans h1).le⟩
  · exact ⟨hL (hp.2.trans h2).le, hU hp.2.le⟩
  · exact ⟨hL hp.2.le, hV hp.1.le⟩
  · exact ⟨hR hp.1.le, hV (h2.trans hp.1).le⟩

theorem i4_p2_outer_section_moments (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    i4ScaleWidth z p = j.sectionUpper z p - j.sectionLower z p ∧
      i4ScaleJ z p = i4P2SectionLog (j.sectionLower z p) (j.sectionUpper z p) ∧
      i4ScaleJ₂ z p = i4P2SectionLogSq (j.sectionLower z p) (j.sectionUpper z p) := by
  obtain ⟨hL, hU⟩ := i4_p2_outer_section_bounds j hz hp
  simp only [i4ScaleWidth, i4ScaleJ, i4ScaleJ₂, hL, hU, and_self]

end QED.ThreeLoopE

end
