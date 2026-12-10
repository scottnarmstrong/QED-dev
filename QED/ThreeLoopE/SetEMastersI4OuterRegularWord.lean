/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Set (e), master I₄: iterated kernels on a segment away from the poles

For a compact interval and continuous kernels, the regular word
starts at one for the empty word and zero for every nonempty word.
The iterated integral is bounded by the product of the integrals
of the absolute values of its kernels.
-/

@[expose] public section

open Set Real Filter MeasureTheory

namespace QED.ThreeLoopE

variable {α : Type*}

/-- Iterated integral starting at an ordinary point of all the kernels. -/
noncomputable def i4OuterRegularWord (K : α → ℝ → ℝ) (c : ℝ) :
    List α → ℝ → ℝ
  | [], _ => 1
  | a :: w, x => ∫ t in c..x, K a t * i4OuterRegularWord K c w t

theorem i4_outer_regular_word_at_start (K : α → ℝ → ℝ) (c : ℝ) {w : List α}
    (hw : w ≠ []) : i4OuterRegularWord K c w c = 0 := by
  cases w with
  | nil => contradiction
  | cons a w => simp [i4OuterRegularWord]

variable {K : α → ℝ → ℝ} {c d : ℝ}

theorem i4_outer_regular_word_continuous (hcd : c ≤ d)
    (hc : ∀ a, ContinuousOn (K a) (Icc c d)) (w : List α) :
    ContinuousOn (i4OuterRegularWord K c w) (Icc c d) := by
  induction w with
  | nil => exact continuousOn_const
  | cons a w ih =>
    have hI : IntervalIntegrable (fun t => K a t * i4OuterRegularWord K c w t) volume c d :=
      ((hc a).mul ih).intervalIntegrable_of_Icc hcd
    have H := intervalIntegral.continuousOn_primitive_interval' hI
      (uIcc_of_le hcd ▸ left_mem_Icc.mpr hcd)
    rw [uIcc_of_le hcd] at H
    exact H

theorem i4_outer_regular_word_hasDerivAt (hc : ∀ a, ContinuousOn (K a) (Icc c d))
    (a : α) (w : List α) {x : ℝ} (hx : x ∈ Ioo c d) :
    HasDerivAt (i4OuterRegularWord K c (a :: w)) (K a x * i4OuterRegularWord K c w x) x := by
  have H := (hc a).mul (i4_outer_regular_word_continuous (hx.1.trans hx.2).le hc w)
  have HI : IntervalIntegrable (fun t => K a t * i4OuterRegularWord K c w t) volume c x :=
    (H.mono (Icc_subset_Icc le_rfl hx.2.le)).intervalIntegrable_of_Icc hx.1.le
  have H' := H.mono (Ioo_subset_Icc_self (a := c) (b := d))
  exact intervalIntegral.integral_hasDerivAt_right HI
    (H'.stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (H.continuousAt (mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self))

/-- The nonnegative integral product that bounds a regular iterated word. -/
noncomputable def i4OuterRegularBound (K : α → ℝ → ℝ) (c d : ℝ) (w : List α) : ℝ :=
  (w.map fun a => ∫ t in c..d, |K a t|).prod

theorem i4_outer_regular_bound_nonneg (K : α → ℝ → ℝ) (hcd : c ≤ d) (w : List α) :
    0 ≤ i4OuterRegularBound K c d w := by
  unfold i4OuterRegularBound
  apply List.prod_nonneg
  intro t ht
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
  exact intervalIntegral.integral_nonneg hcd fun x _ => abs_nonneg _

theorem i4_outer_regular_word_bound (hcd : c ≤ d)
    (hc : ∀ a, ContinuousOn (K a) (Icc c d)) (w : List α) {x : ℝ} (hx : x ∈ Icc c d) :
    |i4OuterRegularWord K c w x| ≤ i4OuterRegularBound K c d w := by
  induction w generalizing x with
  | nil => simp [i4OuterRegularWord, i4OuterRegularBound]
  | cons a w ih =>
    have hsub : Icc c x ⊆ Icc c d := Icc_subset_Icc le_rfl hx.2
    have h₀ := i4_outer_regular_word_continuous hcd hc w
    have hK := (hc a).abs
    have hi₀ : IntervalIntegrable (fun t => |K a t * i4OuterRegularWord K c w t|) volume c x :=
      (((hc a).mul h₀).abs.mono hsub).intervalIntegrable_of_Icc hx.1
    have hi₁ : IntervalIntegrable (fun t => |K a t| * i4OuterRegularBound K c d w) volume c x :=
      ((hK.mono hsub).mul continuousOn_const).intervalIntegrable_of_Icc hx.1
    calc
      _ ≤ ∫ t in c..x, |K a t * i4OuterRegularWord K c w t| := by
        simpa only [i4OuterRegularWord, Real.norm_eq_abs] using
          (intervalIntegral.norm_integral_le_integral_norm
            (f := fun t => K a t * i4OuterRegularWord K c w t) hx.1)
      _ ≤ ∫ t in c..x, |K a t| * i4OuterRegularBound K c d w := by
        refine intervalIntegral.integral_mono_on hx.1 hi₀ hi₁ fun t ht => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (ih (hsub ht)) (abs_nonneg _)
      _ = (∫ t in c..x, |K a t|) * i4OuterRegularBound K c d w :=
        intervalIntegral.integral_mul_const _ _
      _ ≤ (∫ t in c..d, |K a t|) * i4OuterRegularBound K c d w := by
        apply mul_le_mul_of_nonneg_right _ (i4_outer_regular_bound_nonneg K hcd w)
        rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hcd]
        exact setIntegral_mono_set
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).1
            (hK.intervalIntegrable_of_Icc hcd))
          (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (Filter.Eventually.of_forall fun _ h => Ioc_subset_Ioc le_rfl hx.2 h)
      _ = _ := rfl

end QED.ThreeLoopE

end
