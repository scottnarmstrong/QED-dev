/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterVariationUniform
public import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Set (e), master I₄: compact domination for the reciprocal chart

On a compact parameter set, distinct moving roots have uniformly
bounded logarithmic gap derivatives. The kernels away from the zero
root are bounded on an initial segment of the unit interval.
-/

@[expose] public section

open Set Real

namespace QED.ThreeLoopE

variable {α : Type*}

private theorem i4_compact_abs_bound {X : Type*} [TopologicalSpace X]
    {U : Set X} (hU : IsCompact U) {F : X → ℝ} (hF : ContinuousOn F U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ U, |F u| ≤ C := by
  obtain ⟨C, hC⟩ := hU.exists_bound_of_continuousOn hF
  have h (u : X) (hu : u ∈ U) : |F u| ≤ C := by simpa only [Real.norm_eq_abs] using hC u hu
  exact ⟨max C 0, le_max_right _ _, fun u hu => (h u hu).trans (le_max_left _ _)⟩

theorem i4_outer_compact_gap_bound {U : Set ℝ} (hU : IsCompact U)
    {r v : ℝ → α → ℝ} (hr : ∀ a, ContinuousOn (fun u => r u a) U)
    (hv : ∀ a, ContinuousOn (fun u => v u a) U)
    (hinj : ∀ u ∈ U, Function.Injective (r u)) (a d : α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ U, |i4OuterGapVariation (r u) (v u) a d| ≤ C := by
  by_cases h : a = d
  · subst d
    exact ⟨0, le_rfl, fun _ _ => by simp [i4OuterGapVariation]⟩
  apply i4_compact_abs_bound hU
  exact ((hv a).sub (hv d)).div ((hr a).sub (hr d)) (fun u hu => sub_ne_zero.mpr ((hinj u hu).ne h))

private theorem i4_outer_compact_chart_avoids_closed {U : Set ℝ}
    {r : ℝ → α → ℝ} {a s : α} (ha : a ≠ s)
    (hinj : ∀ u ∈ U, Function.Injective (r u)) (hz : ∀ u ∈ U, r u s = 0)
    (hno : ∀ u ∈ U, ∀ e, r u e ∉ Ioo 0 1) {b : ℝ} (hb : b < 1)
    {u : ℝ} (hu : u ∈ U) {t : ℝ} (ht : t ∈ Icc 0 b) : t ≠ r u a := by
  intro he
  rcases eq_or_lt_of_le ht.1 with h₀ | h₀
  · exact (hinj u hu).ne ha (he.symm.trans (h₀.symm.trans (hz u hu).symm))
  · exact hno u hu a (he ▸ ⟨h₀, ht.2.trans_lt hb⟩)

theorem i4_outer_compact_kernel_bound {U : Set ℝ} (hU : IsCompact U)
    {r : ℝ → α → ℝ} (hr : ∀ a, ContinuousOn (fun u => r u a) U)
    (hinj : ∀ u ∈ U, Function.Injective (r u)) {s a : α} (ha : a ≠ s)
    (hz : ∀ u ∈ U, r u s = 0) (hno : ∀ u ∈ U, ∀ e, r u e ∉ Ioo 0 1)
    {b : ℝ} (hb : b < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ U, ∀ t ∈ Ioc (0 : ℝ) b, |(t - r u a)⁻¹| ≤ C := by
  have hc : ContinuousOn (fun p : ℝ × ℝ => (p.2 - r p.1 a)⁻¹) (U ×ˢ Icc 0 b) := by
    refine (continuousOn_snd.sub ((hr a).comp continuousOn_fst (fun _ hp => hp.1))).inv₀ ?_
    intro p hp
    exact sub_ne_zero.mpr (i4_outer_compact_chart_avoids_closed ha hinj hz hno hb hp.1 hp.2)
  obtain ⟨C, hC, h⟩ := i4_compact_abs_bound (hU.prod isCompact_Icc) hc
  exact ⟨C, hC, fun u hu t ht => h (u, t) ⟨hu, ⟨ht.1.le, ht.2⟩⟩⟩

theorem i4_outer_compact_firstcoeff_bound {U : Set ℝ} (hU : IsCompact U)
    {r v : ℝ → α → ℝ} (hr : ∀ a, ContinuousOn (fun u => r u a) U)
    (hv : ∀ a, ContinuousOn (fun u => v u a) U)
    (hinj : ∀ u ∈ U, Function.Injective (r u)) {s : α}
    (hz : ∀ u ∈ U, r u s = 0) (hvz : ∀ u ∈ U, v u s = 0)
    (hno : ∀ u ∈ U, ∀ e, r u e ∉ Ioo 0 1) {b : ℝ} (hb : b < 1) (a : α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ U, ∀ t ∈ Ioc (0 : ℝ) b,
      |-(v u a) * (t - r u a)⁻¹ - i4OuterGapVariation (r u) (v u) s a| ≤ C * t := by
  by_cases ha : a = s
  · subst a
    refine ⟨0, le_rfl, fun u hu t ht => ?_⟩
    simp [i4OuterGapVariation, hvz u hu]
  · have hR : ∀ u ∈ U, r u a ≠ 0 := fun u hu => (hz u hu) ▸ (hinj u hu).ne ha
    obtain ⟨C, hC, h₁⟩ := i4_outer_compact_kernel_bound hU hr hinj ha hz hno hb
    obtain ⟨D, hD, h₂⟩ := i4_compact_abs_bound hU ((hr a).inv₀ hR)
    obtain ⟨M, hM, h₃⟩ := i4_compact_abs_bound hU (hv a)
    refine ⟨M * D * C, by positivity, fun u hu t ht => ?_⟩
    have h₀ : t - r u a ≠ 0 := sub_ne_zero.mpr
      (i4_outer_compact_chart_avoids_closed ha hinj hz hno hb hu ⟨ht.1.le, ht.2⟩)
    have he : -(v u a) * (t - r u a)⁻¹ - i4OuterGapVariation (r u) (v u) s a =
        -(v u a) * (r u a)⁻¹ * (t - r u a)⁻¹ * t := by
      rw [i4OuterGapVariation, hz u hu, hvz u hu, zero_sub, zero_sub, neg_div_neg_eq]
      field_simp [h₀, hR u hu]
      ring
    rw [he, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg ht.1.le]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul (h₃ u hu) (h₂ u hu) (abs_nonneg _) hM)
        (h₁ u hu t ht) (abs_nonneg _) (mul_nonneg hM hD)) ht.1.le

end QED.ThreeLoopE

end
