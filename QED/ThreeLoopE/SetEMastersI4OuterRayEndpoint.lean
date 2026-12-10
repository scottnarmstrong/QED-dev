/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterRayFactor
public import QED.ThreeLoopE.SetEMastersI4P1OuterFiniteTrilog
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-!
# Set (e), master I₄: limits of rational arguments at zero

The argument vanishes, tends to one, or diverges. The leading
coefficient of the factored expression determines the branch in the
inversion formula for the divergent arguments.
-/

@[expose] public section

open Set Real Filter Topology Polynomial
open QED.Polylog QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

theorem i4_ray_monomial_unit_pos (m : I4RayMonomial) (hc : 0 < m.coefficient)
    {x : ℝ} (hx : x ∈ Ioo 0 1) : 0 < m.unit x :=
  mul_pos (mul_pos (mul_pos hc (zpow_pos (sub_pos.mpr hx.2) _))
    (zpow_pos (add_pos zero_lt_one hx.1) _))
    (zpow_pos (i4_ray_letter_factor_pos .quadratic hx) _)

theorem i4_ray_monomial_pos (m : I4RayMonomial) (hc : 0 < m.coefficient)
    {x : ℝ} (hx : x ∈ Ioo 0 1) : 0 < m.value x :=
  mul_pos (zpow_pos hx.1 _) (i4_ray_monomial_unit_pos m hc hx)

private theorem i4_ray_monomial_unit_neg (m : I4RayMonomial) (hc : m.coefficient < 0)
    {x : ℝ} (hx : x ∈ Ioo 0 1) : m.unit x < 0 :=
  mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hc
    (zpow_pos (sub_pos.mpr hx.2) _)) (zpow_pos (add_pos zero_lt_one hx.1) _))
    (zpow_pos (i4_ray_letter_factor_pos .quadratic hx) _)

theorem i4_ray_monomial_neg (m : I4RayMonomial) (hc : m.coefficient < 0)
    {x : ℝ} (hx : x ∈ Ioo 0 1) : m.value x < 0 :=
  mul_neg_of_pos_of_neg (zpow_pos hx.1 _) (i4_ray_monomial_unit_neg m hc hx)

private theorem i4_ray_monomial_zero_of_pos (m : I4RayMonomial) (hn : 0 < m.order) :
    m.value 0 = 0 := by
  rw [I4RayMonomial.value, zero_zpow _ hn.ne', zero_mul]

private theorem i4_ray_monomial_one_of_order_zero (m : I4RayMonomial)
    (hn : m.order = 0) (hm : m.coefficient = 1) : m.value 0 = 1 := by
  simp [I4RayMonomial.value, hn, hm]

theorem i4_ray_monomial_dilog_zero (m : I4RayMonomial) (hn : 0 < m.order) :
    I4OuterLogExpansion (𝓝[>] 0) (fun x => i4RealDilog (m.value x)) 0 := by
  have he := i4_ray_monomial_zero_of_pos m hn
  have hd := i4_outer_dilog_expansion_regular (i4_ray_monomial_value_diff m hn.le)
    (by rw [he]; exact zero_ne_one)
  simpa only [he, i4RealDilog, ite_eq_left zero_lt_one, dilogI_zero, map_zero] using hd

theorem i4_ray_monomial_dilog_one (m q : I4RayMonomial)
    (hn : m.order = 0) (hm : m.coefficient = 1) (hq : q.coefficient ≠ 0)
    (hcomp : ∀ x ∈ Ioo 0 1, 1 - m.value x = q.value x) :
    I4OuterLogExpansion (𝓝[>] 0) (fun x => i4RealDilog (m.value x)) (C (π ^ 2 / 6)) := by
  refine i4_outer_dilog_expansion_one (P := C (log q.coefficient) + C (q.order : ℝ) * X)
    (i4_ray_monomial_value_diff m (hn ▸ le_rfl))
    (i4_ray_monomial_one_of_order_zero m hn hm) ?_
  refine i4_outer_log_expansion_congr (i4_ray_monomial_log_expansion q hq) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  rw [hcomp x hx]

theorem i4_ray_monomial_trilog_zero (m : I4RayMonomial) (hn : 0 < m.order) :
    I4OuterLogExpansion (𝓝[>] 0) (fun x => i4Trilog (m.value x)) 0 := by
  have he := i4_ray_monomial_zero_of_pos m hn
  have ht := i4_outer_trilog_expansion_regular (i4_ray_monomial_value_diff m hn.le)
    (by rw [he]; exact zero_lt_one)
  simpa only [he, i4Trilog_zero, map_zero] using ht

theorem i4_ray_monomial_trilog_one (m : I4RayMonomial)
    (hn : m.order = 0) (hm : m.coefficient = 1) (hlt : ∀ x ∈ Ioo 0 1, m.value x < 1) :
    I4OuterLogExpansion (𝓝[>] 0) (fun x => i4Trilog (m.value x)) (C zeta3) :=
  i4_outer_trilog_expansion_one (i4_ray_monomial_value_diff m (hn ▸ le_rfl))
    (i4_ray_monomial_one_of_order_zero m hn hm)
    (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) hlt)

private theorem i4_ray_monomial_reciprocal (m : I4RayMonomial)
    (hn : m.order < 0) (hc : m.coefficient ≠ 0) :
    DifferentiableAt ℝ (fun x => x ^ (-m.order) / m.unit x) 0 ∧
      (0 : ℝ) ^ (-m.order) / m.unit 0 = 0 := by
  refine ⟨(differentiableAt_zpow.mpr (Or.inr (neg_nonneg.mpr hn.le))).div
    (i4_ray_monomial_unit_diff m) (by rwa [i4_ray_monomial_unit_zero]), ?_⟩
  rw [zero_zpow _ (neg_ne_zero.mpr hn.ne), zero_div]

private theorem i4_ray_monomial_reciprocal_value (m : I4RayMonomial) (x : ℝ) :
    x ^ (-m.order) / m.unit x = 1 / m.value x := by
  rw [I4RayMonomial.value, zpow_neg, div_eq_mul_inv, one_div, mul_inv_rev, mul_comm]

theorem i4_ray_monomial_dilog_large (m : I4RayMonomial) (hn : m.order < 0)
    (hc : m.coefficient ≠ 0) :
    I4OuterLogExpansion (𝓝[>] 0) (fun x => i4RealDilog (m.value x))
      (C (if 0 < m.coefficient then π ^ 2 / 3 else -π ^ 2 / 6) -
        C (1 / 2) * (C (log m.coefficient) + C (m.order : ℝ) * X) ^ 2) := by
  let g : ℝ → ℝ := fun x => x ^ (-m.order) / m.unit x
  obtain ⟨hg, hg0⟩ := i4_ray_monomial_reciprocal m hn hc
  change DifferentiableAt ℝ g 0 at hg
  change g 0 = 0 at hg0
  have hi : ∀ᶠ x in 𝓝[>] 0, g x = 1 / m.value x :=
    Eventually.of_forall (i4_ray_monomial_reciprocal_value m)
  rcases lt_or_gt_of_ne hc with hm | hm
  · rw [ite_eq_right hm.le.not_gt]
    refine i4_outer_dilog_expansion_large_neg hg hg0 ?_ (i4_ray_monomial_log_expansion m hc)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hi] with x hx h
    exact ⟨i4_ray_monomial_neg m hm hx, h⟩
  · rw [ite_eq_left hm]
    refine i4_outer_dilog_expansion_large_pos hg hg0 ?_ (i4_ray_monomial_log_expansion m hc)
    have hG : ∀ᶠ x in 𝓝[>] 0, g x < 1 :=
      (hg.continuousAt.eventually
        (Iio_mem_nhds (show g 0 < 1 by rw [hg0]; exact zero_lt_one))).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hG, hi] with x hx hl h
    rw [show g x = 1 / m.value x from h, one_div] at hl
    exact ⟨(inv_lt_one₀ (i4_ray_monomial_pos m hm hx)).1 hl, h⟩

theorem i4_ray_monomial_trilog_large_neg (m : I4RayMonomial) (hn : m.order < 0)
    (hc : m.coefficient < 0) :
    I4OuterLogExpansion (𝓝[>] 0) (fun x => i4Trilog (m.value x))
      (C (-π ^ 2 / 6) * (C (log m.coefficient) + C (m.order : ℝ) * X) -
        C (1 / 6) * (C (log m.coefficient) + C (m.order : ℝ) * X) ^ 3) := by
  obtain ⟨hg, hg0⟩ := i4_ray_monomial_reciprocal m hn hc.ne
  refine i4_outer_trilog_expansion_large_neg hg hg0 ?_ (i4_ray_monomial_log_expansion m hc.ne)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  exact ⟨i4_ray_monomial_neg m hc hx, i4_ray_monomial_reciprocal_value m x⟩

end QED.ThreeLoopE

end
