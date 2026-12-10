/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterReciprocalFTC
public import QED.ThreeLoopE.SetEMastersI4OuterReciprocalSum
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Set (e), master I₄: differentiating a weighted reciprocal primitive

A term contributes the derivative of its coefficient and, for a
nonempty word, the shorter word times the first reciprocal kernel.
The list representation preserves this split.
-/

@[expose] public section

open Set

namespace QED.ThreeLoopE

variable {α : Type*} [DecidableEq α]

/-- Word terms of the derivative in the chart coordinate. -/
noncomputable def i4ReciprocalWeightedDerivative (r : α → ℝ) (a b : α) (t : ℝ)
    (u : List (((ℝ → ℝ) × (ℝ → ℝ)) × List α)) : I4ReciprocalSum α :=
  u.flatMap fun q =>
    (q.1.2 t, q.2) :: match q.2 with
    | [] => []
    | e :: w => [(q.1.1 t * i4ReciprocalKernel r a b e t, w)]

theorem i4_hasDerivAt_reciprocal_weighted_value {r : α → ℝ} {a b : α}
    (hinj : Function.Injective r) (hab : a ≠ b)
    (hno : ∀ e, i4ReciprocalCoordinate r a b e ∉ Ioo 0 1)
    (u : List (((ℝ → ℝ) × (ℝ → ℝ)) × List α))
    {t : ℝ} (ht : t ∈ Ioo 0 1)
    (hD : ∀ q ∈ u, HasDerivAt q.1.1 (q.1.2 t) t) :
    HasDerivAt (i4ReciprocalWeightedValue r a b (u.map fun q => (q.1.1, q.2)))
      ((i4ReciprocalWeightedDerivative r a b t u).value r a b t) t := by
  induction u with
  | nil => exact hasDerivAt_const t 0
  | cons q u ih =>
    obtain ⟨⟨f, f'⟩, w⟩ := q
    have H := hD ((f, f'), w) List.mem_cons_self
    have h := ih (fun q hq => hD q (List.mem_cons_of_mem _ hq))
    cases w with
    | nil =>
      simp only [i4ReciprocalWeightedDerivative, List.flatMap_cons, List.cons_append,
        List.nil_append, I4ReciprocalSum.value, List.map_cons, List.sum_cons,
        i4ReciprocalWord, i4OuterWord, mul_one]
      apply (HasDerivAt.add H h).congr_of_eventuallyEq
      filter_upwards with x
      simp only [Pi.add_apply, List.map_cons, i4ReciprocalWeightedValue, List.sum_cons,
        i4ReciprocalWord, i4OuterWord, mul_one]
    | cons e w =>
      have H' := H.mul (i4_reciprocal_word_hasDerivAt hinj hab hno e w ht)
      have hd := HasDerivAt.add H' h
      rw [add_assoc, ← mul_assoc] at hd
      exact hd

end QED.ThreeLoopE

end
