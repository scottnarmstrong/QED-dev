/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2ScaleClosed
public import QED.ThreeLoopE.SetEMastersI4P1OuterMappedRay
import QED.ThreeLoopE.SetEMastersI4OuterSymmetry

/-!
# Set (e), master I₄: the quadratic ray in the final coordinate

The scale integrals of the reflected rays agree. Reflection and the
fractional-linear substitution arrange for the quadratic Taylor
coefficient to be a single integral over the unit interval.
-/

@[expose] public section

open MeasureTheory Set Real Filter

namespace QED.ThreeLoopE

private theorem i4_p2_ray_scale_closed_eq {z p : ℝ} (hz : z ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1)
    (hzp : p ≠ z) (hcp : p ≠ 1 - z) (hK : p ≠ z * (1 - z)) :
    i4P2ScaleReduced z p = i4P2ScaleClosed z p := by
  let H := z * (1 - z) / p
  let d := 1 - H
  have hd : d < 1 := sub_lt_self 1 (div_pos (mul_pos hz.1 (sub_pos.mpr hz.2)) hp.1)
  have hd0 : d ≠ 0 := by
    intro h
    apply hK
    have e : z * (1 - z) / p = 1 := by dsimp [d, H] at h; linarith
    have he := (div_eq_iff hp.1.ne').1 e
    simpa only [one_mul] using he.symm
  have hne : p ≠ d := by
    intro h
    have e : p * p = p - z * (1 - z) := by
      calc
        p * p = d * p := congrArg (· * p) h
        _ = p - z * (1 - z) := by
          unfold d H
          rw [sub_mul, one_mul, div_mul_cancel₀ _ hp.1.ne']
    have hv : (p - z) * (p - (1 - z)) = 0 := by linear_combination e
    exact (mul_eq_zero.mp hv).elim ((sub_ne_zero.mpr hzp) ·) ((sub_ne_zero.mpr hcp) ·)
  have hF := (i4P2_scale_correction_regular hz hp).1
  have hI : IntegrableOn (i4P2ScaleCorrection z p) (Ioo 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hF
    have hh := hF.continuousOn_mul (continuousOn_id (s := uIcc 0 1))
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hh
    refine hh.congr_fun ?_ measurableSet_Ioo
    intro s hs
    exact mul_div_cancel₀ _ hs.1.ne'
  unfold i4P2ScaleReduced i4P2ScaleClosed
  dsimp only
  rw [i4_scale_integral_pair hp.2 hd hne (i4P2_scale_poly_integrable hp),
    i4_scale_integral_pair hp.2 hd hne hI,
    i4P2_scale_poly_value hp hp.2 hp.1.ne', i4P2_scale_poly_value hp hd hd0,
    i4P2_scale_correction_value hz hp hp.2 hp.1.ne', i4P2_scale_correction_value hz hp hd hd0,
    i4P2_scale_correction_zero_value hz hp, i4P2_scale_deriv_value hz hp hzp hcp hne hd0]
  rfl

private theorem i4_p2_fiber_scale_eq {z : ℝ} (hz : z ∈ Ioo 0 1) :
    (∫ p in Ioo (0 : ℝ) 1, ∫ s in Ioo (0 : ℝ) 1, i4P2RadialClosed z s p) =
      ∫ p in Ioo (0 : ℝ) 1, i4P2ScaleClosed z p := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    (volume.restrict (Ioo (0 : ℝ) 1)).ae_ne z,
    (volume.restrict (Ioo (0 : ℝ) 1)).ae_ne (1 - z),
    (volume.restrict (Ioo (0 : ℝ) 1)).ae_ne (z * (1 - z))] with p hp h₁ h₂ h₃
  exact (i4P2_integral_scale_reduced hz hp).trans (i4_p2_ray_scale_closed_eq hz hp h₁ h₂ h₃)

private theorem i4_p2_scale_ray_integrable :
    IntegrableOn (fun z => ∫ p in Ioo (0 : ℝ) 1, i4P2ScaleClosed z p) (Ioo 0 1) := by
  let μ := i4UnitVolume
  let F (q : ℝ × (ℝ × ℝ)) := i4P2RadialClosed q.1 q.2.1 q.2.2
  have hF : Integrable F (μ.prod (μ.prod μ)) :=
    (measurePreserving_prodAssoc μ μ μ).symm.integrable_comp_of_integrable i4P2_radial_integrable
  refine hF.integral_prod_left.congr ?_
  have hz : ∀ᵐ z ∂μ, z ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  filter_upwards [hz, hF.prod_right_ae] with z hz hsec
  rw [← i4_p2_fiber_scale_eq hz]
  exact integral_prod_symm (fun p : ℝ × ℝ => i4P2RadialClosed z p.1 p.2) hsec

private theorem i4_p2_scale_ray_reflect {z : ℝ} (hz : z ∈ Ioo 0 1) :
    (∫ p in Ioo (0 : ℝ) 1, i4P2ScaleClosed (1 - z) p) =
      ∫ p in Ioo (0 : ℝ) 1, i4P2ScaleClosed z p := by
  have hz' : 1 - z ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hz.2, sub_lt_self 1 hz.1⟩
  rw [← i4_p2_fiber_scale_eq hz', ← i4_p2_fiber_scale_eq hz]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro p hp
  exact setIntegral_congr_fun measurableSet_Ioo (fun s hs => i4P2_radial_reflect hz hs hp)

/-- The quadratic ray density in the harmonic coordinate. -/
noncomputable def i4P2MappedRay (x : ℝ) : ℝ :=
  (1 + x)⁻¹ ^ 2 * ∫ p in Ioo (0 : ℝ) 1, i4P2ScaleClosed (i4OuterHalfMap x) p

theorem i4P2_mapped_ray_integrable : IntegrableOn i4P2MappedRay (Ioo 0 1) :=
  (i4_integrable_outer_half_map _).1
    (i4_p2_scale_ray_integrable.mono_set (Ioo_subset_Ioo le_rfl (by norm_num)))

theorem i4P2_MappedRay :
    iteratedDeriv 2 i4PInt 0 =
      ((2 * ∫ x in Ioo (0 : ℝ) 1, i4P2MappedRay x : ℝ) : ℂ) := by
  rw [i4P2_ScaleClosed, i4_integral_symm_half i4_p2_scale_ray_integrable
    (fun _ hz => i4_p2_scale_ray_reflect hz), i4_integral_outer_half_map]
  rfl

end QED.ThreeLoopE

end
