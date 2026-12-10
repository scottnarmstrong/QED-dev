/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterFiniteRay
import QED.ThreeLoopE.SetEMastersI4OuterSymmetry
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Set (e), master I₄: the linear density in the final coordinate

Reflection restricts the bounded ray to its lower half. The substitution
`z = x / (1 + x)` sends that half to the standard unit interval.
-/

@[expose] public section

open MeasureTheory Set Real Filter

namespace QED.ThreeLoopE

private theorem i4_p1_fiber_scale_eq {z : ℝ} (hz : z ∈ Ioo 0 1) :
    (∫ p in Ioo (0 : ℝ) 1, ∫ s in Ioo (0 : ℝ) 1, i4P1RadialClosed z s p) =
      ∫ p in Ioo (0 : ℝ) 1, i4P1ScaleValue z p := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  let : NullSingletonClass μ := inferInstanceAs
    (NullSingletonClass (volume.restrict (Ioo (0 : ℝ) 1)))
  apply integral_congr_ae
  have hp : ∀ᵐ p ∂μ, p ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  filter_upwards [hp, μ.ae_ne z, μ.ae_ne (1 - z)] with p hp hpz hpc
  refine i4P1_integral_scale hz hp ?_
  have hgap := i4_outer_slope_gap (z := z) hp.1.ne'
  exact sub_ne_zero.mp
    (hgap ▸ div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hpz) (sub_ne_zero.mpr hpc)) hp.1.ne')

private theorem i4_p1_scale_ray_integrable :
    IntegrableOn (fun z => ∫ p in Ioo (0 : ℝ) 1, i4P1ScaleValue z p) (Ioo 0 1) := by
  let μ := i4UnitVolume
  let F (q : ℝ × (ℝ × ℝ)) := i4P1RadialClosed q.1 q.2.1 q.2.2
  have hF : Integrable F (μ.prod (μ.prod μ)) :=
    (measurePreserving_prodAssoc μ μ μ).symm.integrable_comp_of_integrable i4P1_radial_integrable
  have hi := hF.integral_prod_left
  refine hi.congr ?_
  have hz : ∀ᵐ z ∂μ, z ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  filter_upwards [hz, hF.prod_right_ae] with z hz hsec
  rw [← i4_p1_fiber_scale_eq hz]
  exact integral_prod_symm (fun p : ℝ × ℝ => i4P1RadialClosed z p.1 p.2) hsec

private theorem i4_p1_scale_ray_reflect {z : ℝ} (hz : z ∈ Ioo 0 1) :
    (∫ p in Ioo (0 : ℝ) 1, i4P1ScaleValue (1 - z) p) =
      ∫ p in Ioo (0 : ℝ) 1, i4P1ScaleValue z p := by
  have hz' : 1 - z ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hz.2, sub_lt_self 1 hz.1⟩
  rw [← i4_p1_fiber_scale_eq hz', ← i4_p1_fiber_scale_eq hz]
  simp only [i4P1_radial_reflect]

private theorem i4_p1_finite_ray_ae :
    (fun z => ∫ p in Ioo (0 : ℝ) 1, i4P1ScaleValue z p)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) (1 / 2))] i4P1OuterFiniteRay := by
  have hs : Ioo (0 : ℝ) (1 / 2) ⊆ Ioo 0 1 :=
    Ioo_subset_Ioo le_rfl (by norm_num)
  have hi := ae_restrict_of_ae_restrict_of_subset hs i4P1_ae_scale_integrable
  filter_upwards [hi, ae_restrict_mem measurableSet_Ioo] with z hzi hz
  exact i4_p1_outer_finite_ray_eq hz hzi

private theorem i4_p1_finite_ray_integrable :
    IntegrableOn i4P1OuterFiniteRay (Ioo 0 (1 / 2)) :=
  (i4_p1_scale_ray_integrable.mono_set (Ioo_subset_Ioo le_rfl (by norm_num))).congr
    i4_p1_finite_ray_ae

/-- The fractional-linear map from the unit interval to the lower half. -/
noncomputable def i4OuterHalfMap (x : ℝ) : ℝ := x / (1 + x)

private theorem i4_outer_half_map_image :
    i4OuterHalfMap '' Ioo (0 : ℝ) 1 = Ioo 0 (1 / 2) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h : 0 < 1 + x := add_pos zero_lt_one hx.1
    exact ⟨div_pos hx.1 h, (div_lt_iff₀ h).2 (by linarith [hx.2])⟩
  · intro hz
    have h : 0 < 1 - z := by linarith [hz.2]
    have hx : z / (1 - z) ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos hz.1 h, (div_lt_one₀ h).2 (by linarith [hz.2])⟩
    refine ⟨z / (1 - z), hx, ?_⟩
    have h1 : 0 < 1 + z / (1 - z) := add_pos zero_lt_one hx.1
    unfold i4OuterHalfMap
    field_simp [h.ne', h1.ne']
    ring

private theorem i4_outer_half_map_inj : InjOn i4OuterHalfMap (Ioo (0 : ℝ) 1) := by
  intro x hx y hy h
  have ex := (add_pos zero_lt_one hx.1).ne'
  have ey := (add_pos zero_lt_one hy.1).ne'
  have eq := (div_eq_div_iff ex ey).1 h
  linear_combination eq

private theorem i4_outer_half_map_deriv {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivWithinAt i4OuterHalfMap ((1 + x)⁻¹ ^ 2) (Ioo 0 1) x := by
  have h0 := (add_pos zero_lt_one hx.1).ne'
  have h := (hasDerivAt_id' x).div ((hasDerivAt_id' x).const_add 1) h0
  refine (h.congr_deriv ?_).hasDerivWithinAt
  field_simp [h0]
  ring

theorem i4_integral_outer_half_map (f : ℝ → ℝ) :
    (∫ z in Ioo (0 : ℝ) (1 / 2), f z) =
      ∫ x in Ioo (0 : ℝ) 1, (1 + x)⁻¹ ^ 2 * f (i4OuterHalfMap x) := by
  rw [← i4_outer_half_map_image, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun _ hx => i4_outer_half_map_deriv hx) i4_outer_half_map_inj]
  simp only [abs_sq, smul_eq_mul]

theorem i4_integrable_outer_half_map (f : ℝ → ℝ) :
    IntegrableOn f (Ioo (0 : ℝ) (1 / 2)) ↔
      IntegrableOn (fun x => (1 + x)⁻¹ ^ 2 * f (i4OuterHalfMap x)) (Ioo 0 1) := by
  rw [← i4_outer_half_map_image,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun _ hx => i4_outer_half_map_deriv hx) i4_outer_half_map_inj]
  simp only [abs_sq, smul_eq_mul]

/-- The actual linear ray density in the harmonic coordinate. -/
noncomputable def i4P1MappedRay (x : ℝ) : ℝ :=
  (1 + x)⁻¹ ^ 2 * i4P1OuterFiniteRay (i4OuterHalfMap x)

theorem i4P1_mapped_ray_integrable : IntegrableOn i4P1MappedRay (Ioo 0 1) :=
  (i4_integrable_outer_half_map _).1 i4_p1_finite_ray_integrable

theorem i4P1_MappedRay :
    iteratedDeriv 1 i4PInt 0 =
      ((2 * ∫ x in Ioo (0 : ℝ) 1, i4P1MappedRay x : ℝ) : ℂ) := by
  rw [i4P1_ScaleClosed, i4_integral_symm_half i4_p1_scale_ray_integrable
    (fun _ hz => i4_p1_scale_ray_reflect hz), integral_congr_ae i4_p1_finite_ray_ae,
    i4_integral_outer_half_map]
  rfl

end QED.ThreeLoopE

end
