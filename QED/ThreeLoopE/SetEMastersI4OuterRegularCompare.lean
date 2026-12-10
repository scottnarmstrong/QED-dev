/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterRegularWord
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Set (e), master I₄: stability on a regular segment

The difference between two regular words is controlled by one
kernel difference and a product of absolute kernel integrals.
This estimate applies with a moving cutoff inside the interval.
-/

@[expose] public section

open Set Real Filter MeasureTheory

namespace QED.ThreeLoopE

variable {α : Type*}

/-- Bound obtained by replacing the kernels one at a time. -/
noncomputable def i4OuterRegularDifference (K L : α → ℝ → ℝ) (c d : ℝ) : List α → ℝ
  | [] => 0
  | a :: w => (∫ t in c..d, |K a t - L a t|) * i4OuterRegularBound K c d w +
    (∫ t in c..d, |L a t|) * i4OuterRegularDifference K L c d w

private theorem i4_outer_regular_difference_nonneg (K L : α → ℝ → ℝ) {c d : ℝ}
    (hcd : c ≤ d) (w : List α) : 0 ≤ i4OuterRegularDifference K L c d w := by
  induction w with
  | nil => exact le_rfl
  | cons a w ih =>
    exact add_nonneg
      (mul_nonneg (intervalIntegral.integral_nonneg hcd fun _ _ => abs_nonneg _)
        (i4_outer_regular_bound_nonneg K hcd w))
      (mul_nonneg (intervalIntegral.integral_nonneg hcd fun _ _ => abs_nonneg _) ih)

private theorem i4_outer_regular_integral_mono_right {c x d : ℝ} (hx : x ∈ Icc c d)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc c d)) (hn : ∀ t, 0 ≤ f t) :
    (∫ t in c..x, f t) ≤ ∫ t in c..d, f t := by
  have hcd := hx.1.trans hx.2
  rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hcd]
  exact setIntegral_mono_set
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).1 (hf.intervalIntegrable_of_Icc hcd))
    (Eventually.of_forall hn) (Eventually.of_forall fun _ h => Ioc_subset_Ioc le_rfl hx.2 h)

theorem i4_outer_regular_word_difference {K L : α → ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d)
    (hK : ∀ a, ContinuousOn (K a) (Icc c d)) (hL : ∀ a, ContinuousOn (L a) (Icc c d))
    (w : List α) {x : ℝ} (hx : x ∈ Icc c d) :
    |i4OuterRegularWord K c w x - i4OuterRegularWord L c w x| ≤
      i4OuterRegularDifference K L c d w := by
  induction w generalizing x with
  | nil => simp [i4OuterRegularWord, i4OuterRegularDifference]
  | cons a w ih =>
    let F := i4OuterRegularWord K c w
    let G := i4OuterRegularWord L c w
    let B := i4OuterRegularBound K c d w
    let C := i4OuterRegularDifference K L c d w
    have hsub : Icc c x ⊆ Icc c d := Icc_subset_Icc le_rfl hx.2
    have hF := i4_outer_regular_word_continuous hcd hK w
    have hG := i4_outer_regular_word_continuous hcd hL w
    have HF : IntervalIntegrable (fun t => K a t * F t) volume c x :=
      (((hK a).mul hF).mono hsub).intervalIntegrable_of_Icc hx.1
    have HG : IntervalIntegrable (fun t => L a t * G t) volume c x :=
      (((hL a).mul hG).mono hsub).intervalIntegrable_of_Icc hx.1
    have hAbs : IntervalIntegrable (fun t => |K a t * F t - L a t * G t|) volume c x :=
      (HF.sub HG).abs
    have hM : ContinuousOn (fun t => |K a t - L a t| * B + |L a t| * C) (Icc c d) :=
      (((hK a).sub (hL a)).abs.mul continuousOn_const).add
        ((hL a).abs.mul continuousOn_const)
    have hN (t : ℝ) : 0 ≤ |K a t - L a t| * B + |L a t| * C :=
      add_nonneg (mul_nonneg (abs_nonneg _) (i4_outer_regular_bound_nonneg K hcd w))
        (mul_nonneg (abs_nonneg _) (i4_outer_regular_difference_nonneg K L hcd w))
    change |(∫ t in c..x, K a t * F t) - ∫ t in c..x, L a t * G t| ≤ _
    rw [← intervalIntegral.integral_sub HF HG]
    calc
      _ ≤ ∫ t in c..x, |K a t * F t - L a t * G t| := by
        simpa only [Real.norm_eq_abs] using
          (intervalIntegral.norm_integral_le_integral_norm
            (f := fun t => K a t * F t - L a t * G t) hx.1)
      _ ≤ ∫ t in c..x, |K a t - L a t| * B + |L a t| * C := by
        refine intervalIntegral.integral_mono_on hx.1 hAbs
          ((hM.mono hsub).intervalIntegrable_of_Icc hx.1) fun t ht => ?_
        rw [show K a t * F t - L a t * G t = (K a t - L a t) * F t + L a t * (F t - G t)
          by ring]
        refine (abs_add_le ..).trans ?_
        rw [abs_mul, abs_mul]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (i4_outer_regular_word_bound hcd hK w (hsub ht))
            (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (ih (hsub ht)) (abs_nonneg _))
      _ ≤ ∫ t in c..d, |K a t - L a t| * B + |L a t| * C :=
        i4_outer_regular_integral_mono_right hx hM hN
      _ = _ := by
        have hI : IntervalIntegrable (fun t => |K a t - L a t| * B) volume c d :=
          (((hK a).sub (hL a)).abs.mul continuousOn_const).intervalIntegrable_of_Icc hcd
        have hJ : IntervalIntegrable (fun t => |L a t| * C) volume c d :=
          ((hL a).abs.mul continuousOn_const).intervalIntegrable_of_Icc hcd
        rw [intervalIntegral.integral_add hI hJ]
        simp only [i4OuterRegularDifference, B, C, intervalIntegral.integral_mul_const]

end QED.ThreeLoopE

end
