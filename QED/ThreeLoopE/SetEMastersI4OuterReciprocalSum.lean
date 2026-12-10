/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterReciprocalWord
import QED.ThreeLoopE.SetEMastersI4P1OuterFiniteAnalytic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Set (e), master I₄: finite reciprocal word sums

Prefixing a letter integrates the corresponding logarithmic
kernel. Every nonempty word has zero finite part at the initial
endpoint, including pure words with logarithmic divergence.
-/

@[expose] public section

open Set Real Filter Topology Polynomial

namespace QED.ThreeLoopE

variable {α : Type*} [DecidableEq α]

/-- A finite real linear combination of reciprocal words. -/
abbrev I4ReciprocalSum (α : Type*) := List (ℝ × List α)

/-- Evaluate a reciprocal word sum in the unit coordinate. -/
noncomputable def I4ReciprocalSum.value (r : α → ℝ) (a b : α)
    (u : I4ReciprocalSum α) (x : ℝ) : ℝ :=
  (u.map fun q => q.1 * i4ReciprocalWord r a b q.2 x).sum

/-- Prefix a reciprocal letter, multiplying the coefficient by its weight. -/
def I4ReciprocalSum.prepend (e : α) (c : ℝ) (u : I4ReciprocalSum α) : I4ReciprocalSum α :=
  u.map fun q => (c * q.1, e :: q.2)

/-- The polynomial part of the expansion at the initial endpoint. -/
noncomputable def I4ReciprocalSum.initialPolynomial (a : α) (u : I4ReciprocalSum α) :
    Polynomial ℝ :=
  (u.map fun q => C q.1 *
    (if I4OuterWordZeros a q.2 then C ((q.2.length.factorial : ℝ)⁻¹) * X ^ q.2.length
      else 0)).sum

theorem i4_reciprocal_sum_append_value (r : α → ℝ) (a b : α)
    (u v : I4ReciprocalSum α) (x : ℝ) :
    (u ++ v).value r a b x = u.value r a b x + v.value r a b x := by
  simp only [I4ReciprocalSum.value, List.map_append, List.sum_append]

theorem i4_reciprocal_sum_const_value (r : α → ℝ) (a b : α) (c x : ℝ) :
    I4ReciprocalSum.value r a b [(c, [])] x = c := by
  simp [I4ReciprocalSum.value, i4ReciprocalWord, i4OuterWord]

variable {r : α → ℝ} {a b : α} (hinj : Function.Injective r) (hab : a ≠ b)
variable (hno : ∀ e, i4ReciprocalCoordinate r a b e ∉ Ioo 0 1)

include hinj hab hno in
theorem i4_reciprocal_sum_expansion (u : I4ReciprocalSum α) :
    I4OuterLogExpansion (𝓝[>] 0) (u.value r a b) (u.initialPolynomial a) := by
  induction u with
  | nil =>
    change I4OuterLogExpansion (𝓝[>] 0) (fun _ => 0) 0
    simpa only [map_zero] using i4_outer_log_expansion_const (𝓝[>] 0) 0
  | cons q u ih =>
    have H := i4_outer_log_expansion_add (i4_outer_log_expansion_mul_const
      (i4_reciprocal_word_expansion hinj hab hno q.2) q.1) ih
    exact i4_outer_log_expansion_congr H (Eventually.of_forall fun _ => rfl)

theorem i4_reciprocal_sum_initial_coeff_of_nonempty (a : α) (u : I4ReciprocalSum α)
    (hu : ∀ q ∈ u, q.2 ≠ []) : (u.initialPolynomial a).coeff 0 = 0 := by
  induction u with
  | nil => rfl
  | cons q u ih =>
    have hq : q.2.length ≠ 0 := fun h => hu q List.mem_cons_self (List.length_eq_zero_iff.mp h)
    have H := ih (fun q' hq' => hu q' (List.mem_cons_of_mem _ hq'))
    change (C q.1 *
        (if I4OuterWordZeros a q.2 then C ((q.2.length.factorial : ℝ)⁻¹) * X ^ q.2.length
          else 0) + I4ReciprocalSum.initialPolynomial a u).coeff 0 = 0
    rw [coeff_add, H, add_zero, mul_coeff_zero]
    split <;> simp [mul_coeff_zero, coeff_X_pow, Ne.symm hq]

theorem i4_reciprocal_sum_initial_coeff_const_append (a : α) (c : ℝ)
    (u : I4ReciprocalSum α) (hu : ∀ q ∈ u, q.2 ≠ []) :
    (I4ReciprocalSum.initialPolynomial a ((c, []) :: u)).coeff 0 = c := by
  have H := i4_reciprocal_sum_initial_coeff_of_nonempty a u hu
  change (C c * (if I4OuterWordZeros a ([] : List α)
    then C ((0 : ℕ).factorial : ℝ)⁻¹ * X ^ 0 else 0) +
      u.initialPolynomial a).coeff 0 = c
  simp [H]

include hinj hab hno in
theorem i4_reciprocal_sum_prepend_hasDerivAt (e : α) (c : ℝ) (u : I4ReciprocalSum α)
    {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt ((u.prepend e c).value r a b)
      (c * i4ReciprocalKernel r a b e x * u.value r a b x) x := by
  induction u with
  | nil =>
    change HasDerivAt (fun _ : ℝ => 0) (c * i4ReciprocalKernel r a b e x * 0) x
    rw [mul_zero]
    exact hasDerivAt_const x 0
  | cons q u ih =>
    have h := (i4_reciprocal_word_hasDerivAt hinj hab hno e q.2 hx).const_mul (c * q.1)
    refine ((h.add ih).congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    simp only [I4ReciprocalSum.value, List.map_cons, List.sum_cons]
    ring

include hinj hab hno in
theorem i4_reciprocal_sum_prepend_list_hasDerivAt
    (v : List (ℝ × α)) (u : I4ReciprocalSum α) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (I4ReciprocalSum.value r a b (v.flatMap fun q => u.prepend q.2 q.1))
      ((v.map fun q => q.1 * i4ReciprocalKernel r a b q.2 x).sum * u.value r a b x) x := by
  induction v with
  | nil =>
    change HasDerivAt (fun _ : ℝ => 0) (0 * u.value r a b x) x
    rw [zero_mul]
    exact hasDerivAt_const x 0
  | cons q v ih =>
    have H := i4_reciprocal_sum_prepend_hasDerivAt hinj hab hno q.2 q.1 u hx
    refine ((H.add ih).congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall ?_)
    · simp only [List.map_cons, List.sum_cons, add_mul]
    · intro t
      exact i4_reciprocal_sum_append_value r a b _ _ t

end QED.ThreeLoopE

end
