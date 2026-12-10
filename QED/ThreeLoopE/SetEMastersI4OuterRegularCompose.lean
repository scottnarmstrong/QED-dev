/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterRegularWord
import QED.Polylog.HPLCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Set (e), master I₄: Chen splitting at an ordinary cut

Splitting an interval at an interior point expresses a word in
terms of its values at the cut and regular words beyond the cut.
The proof uses the word differential and the value at the cut.
-/

@[expose] public section

open Set Real Filter Topology
open QED.Polylog.HPL

namespace QED.ThreeLoopE

variable {α : Type*}

/-- Chen sum with an initial prefix reserved for the regular segment. -/
noncomputable def i4OuterRegularCompose (K : α → ℝ → ℝ) (c : ℝ)
    (G : List α → ℝ) (v : List α) : List α → ℝ → ℝ
  | [] => fun x => i4OuterRegularWord K c v x * G []
  | a :: w => fun x => i4OuterRegularWord K c v x * G (a :: w) +
    i4OuterRegularCompose K c G (v ++ [a]) w x

private theorem i4_outer_regular_compose_at_start_nonempty (K : α → ℝ → ℝ) (c : ℝ)
    (G : List α → ℝ) (v w : List α) (hv : v ≠ []) :
    i4OuterRegularCompose K c G v w c = 0 := by
  induction w generalizing v with
  | nil => simp only [i4OuterRegularCompose, i4_outer_regular_word_at_start K c hv, zero_mul]
  | cons a w ih =>
    have hv' : v ++ [a] ≠ [] := by simp
    simp only [i4OuterRegularCompose, i4_outer_regular_word_at_start K c hv, zero_mul,
      zero_add, ih (v ++ [a]) hv']

theorem i4_outer_regular_compose_at_start (K : α → ℝ → ℝ) (c : ℝ)
    (G : List α → ℝ) (w : List α) :
    i4OuterRegularCompose K c G [] w c = G w := by
  cases w with
  | nil => simp [i4OuterRegularCompose, i4OuterRegularWord]
  | cons a w =>
    simp only [i4OuterRegularCompose, i4OuterRegularWord, one_mul, List.nil_append,
      i4_outer_regular_compose_at_start_nonempty K c G [a] w (by simp), add_zero]

variable {K : α → ℝ → ℝ} {c d : ℝ}

theorem i4_outer_regular_compose_continuous (hcd : c ≤ d)
    (hK : ∀ a, ContinuousOn (K a) (Icc c d)) (G : List α → ℝ) (v w : List α) :
    ContinuousOn (i4OuterRegularCompose K c G v w) (Icc c d) := by
  induction w generalizing v with
  | nil =>
    exact (i4_outer_regular_word_continuous hcd hK v).mul continuousOn_const
  | cons a w ih =>
    exact ((i4_outer_regular_word_continuous hcd hK v).mul continuousOn_const).add
      (ih (v ++ [a]))

private theorem i4_outer_regular_compose_prepend_deriv
    (hK : ∀ a, ContinuousOn (K a) (Icc c d)) (G : List α → ℝ) (e : α) (v w : List α)
    {x : ℝ} (hx : x ∈ Ioo c d) :
    HasDerivAt (i4OuterRegularCompose K c G (e :: v) w)
      (K e x * i4OuterRegularCompose K c G v w x) x := by
  induction w generalizing v with
  | nil =>
    exact ((i4_outer_regular_word_hasDerivAt hK e v hx).mul_const (G [])).congr_deriv
      (mul_assoc _ _ _)
  | cons a w ih =>
    have h := (i4_outer_regular_word_hasDerivAt hK e v hx).mul_const (G (a :: w))
    exact (h.add (ih (v ++ [a]))).congr_deriv (by rw [i4OuterRegularCompose]; dsimp only; ring)

theorem i4_outer_regular_compose_hasDerivAt
    (hK : ∀ a, ContinuousOn (K a) (Icc c d)) (G : List α → ℝ) (a : α) (w : List α)
    {x : ℝ} (hx : x ∈ Ioo c d) :
    HasDerivAt (i4OuterRegularCompose K c G [] (a :: w))
      (K a x * i4OuterRegularCompose K c G [] w x) x := by
  have H := (hasDerivAt_const x (G (a :: w))).add
    (i4_outer_regular_compose_prepend_deriv hK G a [] w hx)
  exact (H.congr_deriv (zero_add _)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => by simp only [i4OuterRegularCompose, i4OuterRegularWord,
      one_mul, List.nil_append, Pi.add_apply])

theorem i4_outer_regular_compose_eq
    (hcd : c < d) (hK : ∀ a, ContinuousOn (K a) (Icc c d))
    {F : List α → ℝ → ℝ} (hF0 : ∀ t ∈ Icc c d, F [] t = 1)
    (hF : ∀ a w t, t ∈ Ioo c d → HasDerivAt (F (a :: w)) (K a t * F w t) t)
    (hFc : ∀ w, ContinuousWithinAt (F w) (Icc c d) c)
    (w : List α) {x : ℝ} (hx : x ∈ Ioo c d) :
    i4OuterRegularCompose K c (fun u => F u c) [] w x = F w x := by
  let G := fun u => F u c
  induction w generalizing x with
  | nil =>
    change 1 * F [] c = F [] x
    rw [one_mul, hF0 c (left_mem_Icc.mpr hcd.le), hF0 x (Ioo_subset_Icc_self hx)]
  | cons a w ih =>
    let A := i4OuterRegularCompose K c G [] (a :: w)
    have hD (t : ℝ) (ht : t ∈ Ioo c d) : HasDerivAt (A - F (a :: w)) 0 t := by
      have h := (i4_outer_regular_compose_hasDerivAt hK G a w ht).sub (hF a w t ht)
      exact h.congr_deriv (by rw [ih ht, sub_self])
    have hS : A c - F (a :: w) c = 0 := by
      change i4OuterRegularCompose K c G [] (a :: w) c - F (a :: w) c = 0
      rw [i4_outer_regular_compose_at_start, sub_self]
    have hA := (i4_outer_regular_compose_continuous hcd.le hK G [] (a :: w))
      c (left_mem_Icc.mpr hcd.le)
    have hlim : Tendsto (A - F (a :: w)) (𝓝[>] c) (𝓝 0) := by
      rw [← hS]
      refine (hA.sub (hFc (a :: w))).tendsto.mono_left ?_
      apply nhdsWithin_le_of_mem
      exact mem_of_superset (Ioo_mem_nhdsGT hcd) Ioo_subset_Icc_self
    exact sub_eq_zero.mp (eq_of_hasDerivAt_zero_of_tendsto_right hcd hD hlim x hx)

end QED.ThreeLoopE

end
