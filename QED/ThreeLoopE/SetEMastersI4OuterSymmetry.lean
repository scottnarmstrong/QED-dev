/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1Radial
public import QED.ThreeLoopE.SetEMastersI4P2RadialIntegrable
import QED.Polylog.Reflection

/-!
# Set (e), master I₄: reflection of the remaining ray

Replacing `z` by `1-z` sends the section interval to its reflection about
`x=1/2`. Both bounded moments are invariant because the two section
logarithms enter as their sum.
-/

@[expose] public section

open MeasureTheory Set Real QED.Polylog

namespace QED.ThreeLoopE

private theorem i4_reflected_mixed_prim_sum {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    i4P2ReflectedMixedPrim (1 - x) + i4P2ReflectedMixedPrim x = 2 + π ^ 2 / 6 := by
  unfold i4P2ReflectedMixedPrim
  rw [sub_sub_cancel]
  have h := Li₂_add_Li₂_one_sub hx hx1
  linear_combination h

private theorem i4P2_section_log_reflect (a b : ℝ) :
    i4P2SectionLog (1 - b) (1 - a) = i4P2SectionLog a b := by
  simp only [i4P2SectionLog, sub_sub_cancel]
  ring

private theorem i4P2_section_log_sq_reflect {a b : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    i4P2SectionLogSq (1 - b) (1 - a) = i4P2SectionLogSq a b := by
  simp only [i4P2SectionLogSq, sub_sub_cancel]
  linear_combination 2 * (i4_reflected_mixed_prim_sum ha ha1 -
    i4_reflected_mixed_prim_sum hb hb1)

private theorem i4P1_section_reflect (A r a b : ℝ) :
    i4P1SectionValue A r (1 - b) (1 - a) = i4P1SectionValue A r a b := by
  simp only [i4P1SectionValue, i4P1SectionPrim, sub_sub_cancel]
  ring

private theorem i4P2_section_reflect (A r : ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    i4P2SectionValue A r (1 - b) (1 - a) = i4P2SectionValue A r a b := by
  unfold i4P2SectionValue
  rw [i4P2_section_log_reflect, i4P2_section_log_sq_reflect ha (hab.trans hb) (ha.trans hab) hb]
  ring

private theorem i4_radial_section_reflect_lo (z p : ℝ) :
    max 0 (1 - (1 - (1 - z)) / p) = 1 - min 1 (z / p) := by
  rw [sub_sub_cancel]
  rcases le_total (z / p) 1 with h | h
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
  · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), sub_self]

private theorem i4_radial_section_reflect_hi (z p : ℝ) :
    min 1 ((1 - z) / p) = 1 - max 0 (1 - (1 - z) / p) := by
  rcases le_total ((1 - z) / p) 1 with h | h
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h), sub_sub_cancel]
  · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), sub_zero]

private theorem i4_radial_K_reflect (z : ℝ) : (1 - z) * (1 - (1 - z)) = z * (1 - z) := by ring

/-- The linear radial density is invariant under reflection of the ray. -/
theorem i4P1_radial_reflect (z s p : ℝ) :
    i4P1RadialClosed (1 - z) s p = i4P1RadialClosed z s p := by
  unfold i4P1RadialClosed i4RadialSection
  dsimp only
  rw [i4_radial_K_reflect, i4_radial_section_reflect_lo, i4_radial_section_reflect_hi,
    i4P1_section_reflect]

/-- The quadratic radial density is invariant under reflection of the ray. -/
theorem i4P2_radial_reflect {z s p : ℝ} (hz : z ∈ Ioo 0 1) (hs : s ∈ Ioo 0 1)
    (hp : p ∈ Ioo 0 1) :
    i4P2RadialClosed (1 - z) s p = i4P2RadialClosed z s p := by
  obtain ⟨_, _, _, _, ha, hab, hb⟩ := i4_radial_domain hz hs hp
  unfold i4P2RadialClosed i4RadialSection
  dsimp only
  rw [i4_radial_K_reflect, i4_radial_section_reflect_lo, i4_radial_section_reflect_hi,
    i4P2_section_reflect _ _ ha hab.le hb]

/-- Reflection of the upper half to the lower half of the unit interval. -/
theorem i4_integral_symm_half {f : ℝ → ℝ} (hi : IntegrableOn f (Ioo 0 1))
    (h : ∀ x ∈ Ioo (0 : ℝ) 1, f (1 - x) = f x) :
    (∫ x in Ioo (0 : ℝ) 1, f x) = 2 * ∫ x in Ioo (0 : ℝ) (1 / 2), f x := by
  have h₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h₁ : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hL : IntervalIntegrable f volume 0 (1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le h₀).2
      (hi.mono_set (Ioo_subset_Ioo le_rfl h₁))
  have hR : IntervalIntegrable f volume (1 / 2) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le h₁).2
      (hi.mono_set (Ioo_subset_Ioo h₀ le_rfl))
  have e : (∫ x in (1 / 2 : ℝ)..1, f x) = ∫ x in (0 : ℝ)..(1 / 2), f (1 - x) := by
    rw [intervalIntegral.integral_comp_sub_left]
    norm_num
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals hL hR, e,
    intervalIntegral.integral_of_le h₀, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le h₀, integral_Ioc_eq_integral_Ioo]
  rw [setIntegral_congr_fun measurableSet_Ioo (fun x hx =>
    h x (Ioo_subset_Ioo le_rfl h₁ hx))]
  ring

end QED.ThreeLoopE

end
