/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterDilog
public import QED.ThreeLoopE.SetEMastersI4P2ScaleTrilog
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Set (e), master I₄: unit arguments in the scalar finite parts

At minus one the integral dilogarithm and trilogarithm agree with
their power-series endpoint values by continuity. At one the
trilogarithm uses the integrable extension of its endpoint kernel.
-/

@[expose] public section

open Set Real Filter Topology MeasureTheory QED.Polylog QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

private theorem i4_extend_neg_one {f g : ℝ → ℝ}
    (hf : ContinuousAt f (-1)) (hg : ContinuousOn g (Icc (-1) 1))
    (h : ∀ t ∈ Ioo (-1) 1, f t = g t) : f (-1) = g (-1) := by
  have hI : Ioo (-1 : ℝ) 1 ∈ 𝓝[>] (-1 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
  have he : f =ᶠ[𝓝[>] (-1 : ℝ)] g :=
    Filter.Eventually.mono hI fun u hu => h u hu
  have hlim : Tendsto g (𝓝[>] (-1 : ℝ)) (𝓝 (g (-1))) :=
    (hg (-1) (by norm_num : (-1 : ℝ) ∈ Icc (-1) 1)).mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (mem_of_superset hI Ioo_subset_Icc_self)))
  exact tendsto_nhds_unique_of_eventuallyEq
    (hf.tendsto.mono_left nhdsWithin_le_nhds) hlim he

theorem i4_outer_real_dilog_at_zero : i4RealDilog 0 = 0 := by
  simp [i4RealDilog]

theorem i4_outer_real_dilog_at_one : i4RealDilog 1 = π ^ 2 / 6 := by
  simp [i4RealDilog]

theorem i4_outer_real_dilog_at_neg_one : i4RealDilog (-1) = -π ^ 2 / 12 := by
  rw [i4RealDilog, ite_eq_left (by norm_num : (-1 : ℝ) < 1)]
  rw [i4_extend_neg_one
    (hasDerivAt_dilogI (by norm_num : (-1 : ℝ) < 1)).continuousAt
    continuousOn_Li₂ (fun _ hx => dilogI_eq_Li₂ hx), Li₂_neg_one]

theorem i4_outer_trilog_at_neg_one : i4Trilog (-1) = -(3 / 4) * zeta3 := by
  rw [i4_extend_neg_one
    (i4_hasDerivAt_trilog (by norm_num : (-1 : ℝ) < 1)).continuousAt
    continuousOn_Li₃ (fun _ hx => i4Trilog_eq_Li₃ hx), Li₃_neg_one]

theorem i4_outer_trilog_at_one : i4Trilog 1 = zeta3 := by
  let G (t : ℝ) : ℝ := if t = 0 then 1 else Li₂ t / t
  have hEq (t : ℝ) (ht : t ∈ Ioo 0 1) : G t = i4TrilogKernel t := by
    simp [G, i4TrilogKernel, ht.1.ne', dilogI_eq_Li₂
      ⟨(by norm_num : (-1 : ℝ) < 0).trans ht.1, ht.2⟩]
  have hG : ContinuousOn G (Icc 0 1) := by
    intro t ht
    by_cases h0 : t = 0
    · subst t
      have h₀ : ContinuousAt i4TrilogKernel 0 :=
        i4_continuousOn_trilog_kernel.continuousAt (Iio_mem_nhds zero_lt_one)
      have h : ContinuousWithinAt i4TrilogKernel (Icc 0 1) 0 := h₀.continuousWithinAt
      refine h.congr_of_eventuallyEq ?_ (by simp [G, i4TrilogKernel])
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))] with x hx hx'
      by_cases h : x = 0
      · simp [G, i4TrilogKernel, h]
      · exact hEq x ⟨lt_of_le_of_ne hx.1 (Ne.symm h), hx'⟩
    · apply (ContinuousWithinAt.div
        (continuousOn_Li₂ t (Icc_subset_Icc (by norm_num) le_rfl ht) |>.mono
          (Icc_subset_Icc (by norm_num) le_rfl)) continuousWithinAt_id h0).congr_of_eventuallyEq
      · have hh : ∀ᶠ x in 𝓝 t, x ≠ 0 := isOpen_ne.mem_nhds h0
        filter_upwards [hh.filter_mono nhdsWithin_le_nhds] with x hx
        simp [G, hx]
      · simp [G, h0]
  have hI : IntervalIntegrable i4TrilogKernel volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      (hG.intervalIntegrable_of_Icc zero_le_one)).congr ?_
    exact (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hEq)
  have hc : ContinuousWithinAt i4Trilog (Icc 0 1) 1 :=
    intervalIntegral.continuousWithinAt_primitive (a := 0) (measure_singleton 1)
      (by simpa only [min_self, max_eq_right zero_le_one] using hI)
  have hI' : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
  have hlim : Tendsto i4Trilog (𝓝[<] 1) (𝓝 (i4Trilog 1)) :=
    hc.tendsto.mono_left (le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (mem_of_superset hI' Ioo_subset_Icc_self)))
  exact tendsto_nhds_unique hlim i4_tendsto_trilog_one

end QED.ThreeLoopE

end
