/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterWordUniform
import QED.Polylog.ParamHPL
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Set (e), master I₄: convergence of reciprocal words on initial subintervals

A common bound for non-basepoint kernels supplies an integrable
majorant for each successive word integral. Pointwise kernel
convergence then gives convergence of the words at interior arguments.
-/

@[expose] public section

open Set Real Filter Topology MeasureTheory
open QED.Polylog.ParamHPL QED.Polylog.HPL

namespace QED.ThreeLoopE

variable {α : Type*} [DecidableEq α]

theorem i4_outer_word_tendsto_family {l : Filter ℝ} [l.IsCountablyGenerated]
    {K : ℝ → α → ℝ → ℝ} {K₀ : α → ℝ → ℝ} {a : α} {U : Set ℝ}
    (hU : U ∈ l)
    (hzero : ∀ u ∈ U, ∀ t, K u a t = t⁻¹)
    (hc : ∀ u ∈ U, ∀ e, ContinuousOn (K u e) (Ioo 0 1))
    (hbounded : ∀ e ≠ a, ∀ b < (1 : ℝ), ∃ M : ℝ, 0 ≤ M ∧
      ∀ u ∈ U, ∀ t ∈ Ioc (0 : ℝ) b, |K u e t| ≤ M)
    (hK : ∀ e, ∀ t ∈ Ioo (0 : ℝ) 1, Tendsto (fun u => K u e t) l (𝓝 (K₀ e t)))
    (w : List α) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    Tendsto (fun u => i4OuterWord (K u) a w t) l (𝓝 (i4OuterWord K₀ a w t)) := by
  have hcW (w : List α) (u : ℝ) (hu : u ∈ U) :
      ContinuousOn (i4OuterWord (K u) a w) (Ioo 0 1) := by
    cases w with
    | nil => exact continuousOn_const
    | cons e w =>
      intro x hx
      refine (i4_hasDerivAt_outer_word_cons (hzero u hu) (hc u hu) ?_ e w hx).continuousAt
        |>.continuousWithinAt
      intro c ha b hb
      obtain ⟨M, hM, h⟩ := hbounded c ha b hb
      exact ⟨M, hM, h u hu⟩
  induction w generalizing t with
  | nil => exact tendsto_const_nhds
  | cons e w ih =>
    by_cases hw : I4OuterWordZeros a (e :: w)
    · simp only [i4_outer_word_of_zeros hw]
      exact tendsto_const_nhds
    have hDom : ∃ C : ℝ, ∀ u ∈ U, ∀ x ∈ Ioc (0 : ℝ) t,
        |K u e x * i4OuterWord (K u) a w x| ≤ C * x ^ (-(1 / 2) : ℝ) := by
      by_cases he : e = a
      · subst e
        have hW : ¬ I4OuterWordZeros a w := fun hw' => hw (i4_outer_word_zeros_cons.mpr ⟨rfl, hw'⟩)
        obtain ⟨C, _, hC⟩ := i4_outer_word_bound_uniform ht.2 hzero
          (fun e he => hbounded e he t ht.2) hW
        refine ⟨C, fun u hu x hx => ?_⟩
        rw [hzero u hu x, abs_mul, abs_of_nonneg (inv_nonneg.mpr hx.1.le)]
        calc
          _ ≤ x⁻¹ * (C * x ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hC u hu x hx) (inv_nonneg.mpr hx.1.le)
          _ = C * x ^ (-(1 / 2) : ℝ) := by
            rw [show -(1 / 2 : ℝ) = 1 / 2 - 1 by norm_num, rpow_sub_one hx.1.ne']
            ring
      · obtain ⟨M, hM, hM'⟩ := hbounded e he t ht.2
        obtain ⟨C, _, hC⟩ := i4_outer_word_bound_uniform_inv ht.2 hzero
          (fun e he => hbounded e he t ht.2) w
        refine ⟨M * C, fun u hu x hx => ?_⟩
        rw [abs_mul, mul_assoc]
        exact mul_le_mul (hM' u hu x hx) (hC u hu x hx) (abs_nonneg _) hM
    obtain ⟨C, hC⟩ := hDom
    have hmeas : ∀ᶠ u in l, AEStronglyMeasurable
        (fun x => K u e x * i4OuterWord (K u) a w x) (volume.restrict (Ioo 0 t)) := by
      filter_upwards [hU] with u hu
      exact ContinuousOn.aestronglyMeasurable
        (((hc u hu e).mul (hcW w u hu)).mono (Ioo_subset_Ioo le_rfl ht.2.le))
        measurableSet_Ioo
    have hbound : ∀ᶠ u in l, ∀ x ∈ Ioo (0 : ℝ) t,
        |K u e x * i4OuterWord (K u) a w x| ≤ C * x ^ (-(1 / 2) : ℝ) :=
      Filter.Eventually.mono hU fun u hu x hx => hC u hu x ⟨hx.1, hx.2.le⟩
    have hI : IntegrableOn (fun x : ℝ => C * x ^ (-(1 / 2) : ℝ)) (Ioo 0 t) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).1
        ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1/2))).const_mul C)
    have hlim (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) t) :
        Tendsto (fun u => K u e x * i4OuterWord (K u) a w x) l
          (𝓝 (K₀ e x * i4OuterWord K₀ a w x)) :=
      (hK e x (Ioo_subset_Ioo le_rfl ht.2.le hx)).mul (ih (Ioo_subset_Ioo le_rfl ht.2.le hx))
    have h := tendsto_setIntegral_param measurableSet_Ioo hmeas hbound hI hlim
    simpa only [i4OuterWord, ite_eq_right hw, intervalIntegral.integral_of_le ht.1.le,
      integral_Ioc_eq_integral_Ioo] using h

end QED.ThreeLoopE

end
