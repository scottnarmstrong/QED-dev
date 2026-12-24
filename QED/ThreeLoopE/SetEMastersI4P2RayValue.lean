/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4Def
public import QED.ThreeLoopE.SetEMastersI4P2ScaleClosed
public import QED.ThreeLoopE.SetEMastersI4P2OuterHPL
public import QED.ThreeLoopE.SetEMastersI4P1OuterMappedRay
import QED.ThreeLoopE.SetEMastersI4P2RayPrimitiveCheck
import QED.ThreeLoopE.SetEMastersI4P2OuterSectorIntegral
import QED.ThreeLoopE.SetEMastersI4P2OuterMappedRay
import QED.ThreeLoopE.SetEMastersI4P2OuterFibers
import QED.ThreeLoopE.SetEMastersI4P2OuterHPLValue
import QED.ThreeLoopE.SetEMastersI4PlanP1Value

/-!
# Set (e), master I₄: the second coefficient and the expansion

The four sector integrals of the closed scale integral add up to the
harmonic density of the final coordinate. The comparison is a finite
computation with integer combinations of ray words. The value of the
second coefficient and the expansion of the master follow.
-/

@[expose] public section

open Set Real MeasureTheory QED.Polylog QED.ThreeLoopD

namespace QED.ThreeLoopE

private theorem i4_p2_half_mem {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4OuterHalfMap x ∈ Ioo 0 (1 / 2) := by
  have h : 0 < 1 + x := add_pos zero_lt_one hx.1
  exact ⟨div_pos hx.1 h, (div_lt_iff₀ h).2 (by linarith [hx.2])⟩

/-- **The ray identity.** The integral of the closed scale integral over a ray is the harmonic
density of the final coordinate. -/
theorem i4_p2_ray_eq_hpl_density {x : ℝ} (hx : x ∈ Ioo 0 1)
    (hi : IntegrableOn (i4P2ScaleClosed (i4OuterHalfMap x)) (Ioo 0 1)) :
    (∫ p in Ioo (0 : ℝ) 1, i4P2ScaleClosed (i4OuterHalfMap x) p) =
      (1 + x) ^ 2 * i4P2HPLDensity x := by
  have hz := i4_p2_half_mem hx
  have hs (j : I4ReciprocalSector) := I4P2Density.sector_integral j (i4_p2_density_integral j)
    (i4_p2_density_valid j) hx hz (i4_p2_outer_sector_integrable j hz hi)
    fun p hp => i4_p2_scale_closed_eq_words j hz hp
  have h := I4P2RayGraded.value_of_isZero (i4OuterHalfMap x) x 4 i4_p2_sector_sum
  simp only [I4P2RayGraded.value_add, I4P2RayGraded.value_imul, i4P2SectorTotal, hs,
    i4_p2_ray_target_density hx, I4P2RayPoly.intValue] at h
  rw [i4_p2_outer_sector_integral _ hz hi]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have h₀ : x ≠ 0 := hx.1.ne'
  have h₁ : 1 - x ≠ 0 := by linarith [hx.2]
  have h₂ : 1 + x ≠ 0 := by linarith [hx.1]
  have hD : i4P2RayDenom (i4OuterHalfMap x) = x ^ 2 * (1 - x) / (1 + x) ^ 5 := by
    unfold i4P2RayDenom i4OuterHalfMap
    field_simp
    ring
  have hD₀ : i4P2RayDenom (i4OuterHalfMap x) ≠ 0 := by
    rw [hD]
    positivity
  apply mul_left_cancel₀ hD₀
  have hr : i4P2RayDenom (i4OuterHalfMap x) * ((1 + x) ^ 2 * i4P2HPLDensity x) =
      x ^ 2 * (1 - x) / (1 + x) ^ 3 * i4P2HPLDensity x := by
    rw [hD]
    field_simp
  rw [hr]
  push_cast at h
  linear_combination h / 16

private theorem i4_p2_mapped_ray_ae :
    i4P2MappedRay =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] i4P2HPLDensity := by
  let N : Set ℝ := {z | z ∈ Ioo (0 : ℝ) 1 ∧ ¬IntegrableOn (i4P2ScaleClosed z) (Ioo 0 1)}
  have hN : volume N = 0 := by
    have h := (ae_restrict_iff' measurableSet_Ioo).mp i4_p2_scale_closed_fibers_integrable
    rw [ae_iff] at h
    simpa only [N, Classical.not_imp] using h
  have hd : DifferentiableOn ℝ (fun z : ℝ => z / (1 - z)) N := fun z hz =>
    (differentiableAt_id.div (differentiableAt_id.const_sub 1)
      (sub_pos.mpr hz.1.2).ne').differentiableWithinAt
  have hM := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd hN
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo, ae_iff]
  refine measure_mono_null (fun x hx => ?_) hM
  simp only [mem_ofPred_eq, Classical.not_imp] at hx
  obtain ⟨hx, hne⟩ := hx
  have h₂ : 1 + x ≠ 0 := by linarith [hx.1]
  have hz := i4_p2_half_mem hx
  refine ⟨i4OuterHalfMap x, ⟨⟨hz.1, by linarith [hz.2]⟩, fun hi => hne ?_⟩, ?_⟩
  · rw [i4P2MappedRay, i4_p2_ray_eq_hpl_density hx hi, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ h₂,
      one_pow, one_mul]
  · simp only [i4OuterHalfMap]
    field_simp
    ring

/-- The second derivative of the reduced master at zero. -/
theorem iteratedDeriv_two_i4PInt_zero : iteratedDeriv 2 i4PInt 0 / 2 = i4P2 := by
  have hi : IntegrableOn i4P2HPLDensity (Ioo 0 1) :=
    i4P2_mapped_ray_integrable.congr i4_p2_mapped_ray_ae
  rw [i4P2_MappedRay, integral_congr_ae i4_p2_mapped_ray_ae, i4_integral_p2_hpl_density hi, i4P2,
    laportaC1, laportaC2]
  push_cast
  ring

/-- **The expansion of the master I₄ through first order.** -/
theorem hasTruncLaurent_setEMasterI4 : HasTruncLaurent setEMasterI4 setELaurentI4 2 :=
  hasTruncLaurent_setEMasterI4_of_coeffs i4PInt_zero_eq iteratedDeriv_one_i4PInt_zero
    iteratedDeriv_two_i4PInt_zero

end QED.ThreeLoopE

end
