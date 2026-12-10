/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterFiniteAnalytic
public import QED.ThreeLoopE.SetEMastersI4P1OuterInversion
import QED.Polylog.Reflection

/-!
# Set (e), master I₄: dilogarithms in endpoint expansions

Euler reflection removes the logarithmic singularity of the derivative
at one. Inversion reduces unbounded positive and negative arguments to
a regular reciprocal argument and the square of a logarithm.
-/

public section

open Set Real Filter Topology Polynomial QED.Polylog QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

theorem i4_outer_dilog_reflect (x : ℝ) :
    i4RealDilog x + i4RealDilog (1 - x) = π ^ 2 / 6 - log x * log (1 - x) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [i4RealDilog, ite_eq_left (hx.trans zero_lt_one), i4RealDilog,
      ite_eq_right (not_lt.mpr (by linarith : 1 ≤ 1 - x)), sub_sub_cancel]
    ring
  · simp [i4RealDilog, dilogI_zero]
  rcases lt_trichotomy x 1 with h | rfl | h
  · have hc : 0 < 1 - x := sub_pos.mpr h
    have hc' : 1 - x < 1 := sub_lt_self _ hx
    rw [i4RealDilog, ite_eq_left h, i4RealDilog, ite_eq_left hc',
      dilogI_eq_Li₂ ⟨by linarith, h⟩, dilogI_eq_Li₂ ⟨by linarith, hc'⟩]
    exact Li₂_add_Li₂_one_sub hx.le h.le
  · simp [i4RealDilog, dilogI_zero]
  · rw [i4RealDilog, ite_eq_right (not_lt.mpr h.le), i4RealDilog,
      ite_eq_left (sub_lt_self _ hx)]
    ring

private theorem i4_outer_dilog_diff {x : ℝ} (h : x ≠ 1) : DifferentiableAt ℝ i4RealDilog x := by
  by_cases hx : x = 0
  · subst x
    have hD := hasDerivAt_dilogI (show (0 : ℝ) < 1 from zero_lt_one)
    refine (hD.congr_of_eventuallyEq ?_).differentiableAt
    filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one)] with t ht
    rw [i4RealDilog, ite_eq_left (mem_Iio.mp ht)]
  · exact (i4_hasDerivAt_real_dilog h hx).differentiableAt

theorem i4_outer_dilog_expansion_regular {f : ℝ → ℝ}
    (hd : DifferentiableAt ℝ f 0) (h1 : f 0 ≠ 1) :
    I4OuterLogExpansion (𝓝[>] 0) (fun u => i4RealDilog (f u)) (C (i4RealDilog (f 0))) :=
  i4_outer_log_expansion_of_differentiable ((i4_outer_dilog_diff h1).comp 0 hd)

theorem i4_outer_dilog_expansion_one {f : ℝ → ℝ} {P : Polynomial ℝ}
    (hd : DifferentiableAt ℝ f 0) (h1 : f 0 = 1)
    (hl : I4OuterLogExpansion (𝓝[>] 0) (fun u => log (1 - f u)) P) :
    I4OuterLogExpansion (𝓝[>] 0) (fun u => i4RealDilog (f u)) (C (π ^ 2 / 6)) := by
  have hd0 : f 0 ≠ 0 := by rw [h1]; norm_num
  have hl₁ := i4_outer_log_expansion_of_differentiable (hd.log hd0)
  rw [h1, log_one, map_zero] at hl₁
  have hd₁ := i4_outer_dilog_expansion_regular (f := fun u => 1 - f u)
    (hd.const_sub 1) (by simp [h1])
  have he : i4RealDilog (1 - f 0) = 0 := by simp [h1, i4RealDilog, dilogI_zero, zero_lt_one]
  rw [he, map_zero] at hd₁
  have h := i4_outer_log_expansion_sub
    (i4_outer_log_expansion_sub (i4_outer_log_expansion_const (𝓝[>] 0) (π ^ 2 / 6))
      (i4_outer_log_expansion_mul hl₁ hl)) hd₁
  simp only [zero_mul, sub_zero] at h
  refine i4_outer_log_expansion_congr h (Eventually.of_forall fun u => ?_)
  linarith [i4_outer_dilog_reflect (f u)]

theorem i4_outer_dilog_expansion_large_pos {f g : ℝ → ℝ} {P : Polynomial ℝ}
    (hg : DifferentiableAt ℝ g 0) (hg0 : g 0 = 0)
    (hf : ∀ᶠ u in 𝓝[>] 0, 1 < f u ∧ g u = 1 / f u)
    (hl : I4OuterLogExpansion (𝓝[>] 0) (fun u => log (f u)) P) :
    I4OuterLogExpansion (𝓝[>] 0) (fun u => i4RealDilog (f u))
      (C (π ^ 2 / 3) - C (1 / 2) * P ^ 2) := by
  have hi := i4_outer_dilog_expansion_regular hg (by simp [hg0])
  rw [hg0, show i4RealDilog 0 = 0 by simp [i4RealDilog, dilogI_zero, zero_lt_one], map_zero] at hi
  have H := i4_outer_log_expansion_sub
    (i4_outer_log_expansion_sub (i4_outer_log_expansion_const (𝓝[>] 0) (π ^ 2 / 3))
      (i4_outer_log_expansion_mul_const (i4_outer_log_expansion_pow hl 2) (1 / 2))) hi
  rw [sub_zero] at H
  refine i4_outer_log_expansion_congr H ?_
  filter_upwards [hf] with u hu
  rw [hu.2]
  linarith [i4_outer_dilog_inv_pos hu.1]

theorem i4_outer_dilog_expansion_large_neg {f g : ℝ → ℝ} {P : Polynomial ℝ}
    (hg : DifferentiableAt ℝ g 0) (hg0 : g 0 = 0)
    (hf : ∀ᶠ u in 𝓝[>] 0, f u < 0 ∧ g u = 1 / f u)
    (hl : I4OuterLogExpansion (𝓝[>] 0) (fun u => log (f u)) P) :
    I4OuterLogExpansion (𝓝[>] 0) (fun u => i4RealDilog (f u))
      (C (-π ^ 2 / 6) - C (1 / 2) * P ^ 2) := by
  have hi := i4_outer_dilog_expansion_regular hg (by simp [hg0])
  rw [hg0, show i4RealDilog 0 = 0 by simp [i4RealDilog, dilogI_zero, zero_lt_one], map_zero] at hi
  have H := i4_outer_log_expansion_sub
    (i4_outer_log_expansion_sub (i4_outer_log_expansion_const (𝓝[>] 0) (-π ^ 2 / 6))
      (i4_outer_log_expansion_mul_const (i4_outer_log_expansion_pow hl 2) (1 / 2))) hi
  rw [sub_zero] at H
  refine i4_outer_log_expansion_congr H ?_
  filter_upwards [hf] with u hu
  have hh := i4_outer_dilog_inv_neg (neg_pos.mpr hu.1)
  rw [neg_neg, div_neg, neg_neg, log_neg_eq_log, ← hu.2] at hh
  linarith

end QED.ThreeLoopE

end
