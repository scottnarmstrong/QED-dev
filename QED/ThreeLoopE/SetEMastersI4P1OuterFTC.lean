/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterKernel
public import QED.ThreeLoopE.SetEMastersI4P1ScaleReduce

/-!
# Set (e), master I₄: finite endpoint limits of the linear primitive

The scale integrals are integrable along almost every ray. On each
reciprocal-coordinate interval a primitive of an integrable function
then has finite one-sided limits even if its individual terms diverge.
-/

public section

open MeasureTheory Set Real Filter Topology
open scoped Interval

namespace QED.ThreeLoopE

theorem i4_outer_finite_limits {F f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hi : IntervalIntegrable f volume a b)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt F (f t) t) :
    ∃ r s, Tendsto F (𝓝[>] a) (𝓝 r) ∧ Tendsto F (𝓝[<] b) (𝓝 s) ∧
      (∫ t in a..b, f t) = s - r := by
  obtain ⟨m, hm⟩ := nonempty_Ioo.mpr hab
  let G : ℝ → ℝ := fun t => F m + ∫ x in m..t, f x
  have he (t : ℝ) (ht : t ∈ Ioo a b) : G t = F t := by
    have hs : uIcc m t ⊆ Ioo a b := by
      intro x hx
      exact ⟨(lt_min hm.1 ht.1).trans_le hx.1, hx.2.trans_lt (max_lt hm.2 ht.2)⟩
    rw [show G t = F m + ∫ x in m..t, f x from rfl,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hd x (hs hx))
        (hi.mono_set (fun _ hx => (uIcc_of_le hab.le).symm ▸ Ioo_subset_Icc_self (hs hx)))]
    ring
  have hG : ContinuousOn G (Icc a b) := by
    rw [← uIcc_of_le hab.le]
    exact continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval' hi
      (uIcc_of_le hab.le ▸ Ioo_subset_Icc_self hm))
  have ha : Tendsto F (𝓝[>] a) (𝓝 (G a)) := by
    refine ((hG a (left_mem_Icc.mpr hab.le)).tendsto.mono_left ?_).congr' ?_
    · apply nhdsWithin_le_of_mem
      filter_upwards [Ioo_mem_nhdsGT hab] with t ht
      exact Ioo_subset_Icc_self ht
    · filter_upwards [Ioo_mem_nhdsGT hab] with t ht
      exact he t ht
  have hb : Tendsto F (𝓝[<] b) (𝓝 (G b)) := by
    refine ((hG b (right_mem_Icc.mpr hab.le)).tendsto.mono_left ?_).congr' ?_
    · apply nhdsWithin_le_of_mem
      filter_upwards [Ioo_mem_nhdsLT hab] with t ht
      exact Ioo_subset_Icc_self ht
    · filter_upwards [Ioo_mem_nhdsLT hab] with t ht
      exact he t ht
  exact ⟨G a, G b, ha, hb, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    hab hd hi ha hb⟩

theorem i4P1_ae_scale_integrable :
    ∀ᵐ z ∂i4UnitVolume, Integrable (i4P1ScaleValue z) i4UnitVolume := by
  let μ := i4UnitVolume
  let : NullSingletonClass μ := inferInstanceAs
    (NullSingletonClass (volume.restrict (Ioo (0 : ℝ) 1)))
  let F (q : ℝ × (ℝ × ℝ)) := i4P1RadialClosed q.1 q.2.1 q.2.2
  have hj : Integrable F (μ.prod (μ.prod μ)) :=
    (measurePreserving_prodAssoc μ μ μ).symm.integrable_comp_of_integrable i4P1_radial_integrable
  have hz : ∀ᵐ z ∂μ, z ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  filter_upwards [hj.prod_right_ae, hz] with z hF hz
  have hi : Integrable (fun p => ∫ s, i4P1RadialClosed z s p ∂μ) μ := hF.integral_prod_right
  refine hi.congr ?_
  have hp : ∀ᵐ p ∂μ, p ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  filter_upwards [hp, μ.ae_ne z, μ.ae_ne (1 - z)] with p hp hpz hpc
  refine i4P1_integral_scale hz hp ?_
  have hgap := i4_outer_slope_gap (z := z) hp.1.ne'
  exact sub_ne_zero.mp
    (hgap ▸ div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hpz) (sub_ne_zero.mpr hpc)) hp.1.ne')

end QED.ThreeLoopE

end
