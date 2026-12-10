/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterReciprocalSum
public import QED.ThreeLoopE.SetEMastersI4P1OuterFactorPolylog
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Set (e), master I₄: factored logarithms in the reciprocal alphabet

After affine normalization, the logarithmic derivative of a
factored argument is a weighted sum of reciprocal kernels.
The finite part at the left endpoint determines its
reciprocal word expansion.
-/

@[expose] public section

open Set Real Filter Topology Polynomial

namespace QED.ThreeLoopE

variable {α : Type*} [DecidableEq α]

/-- Affine factors in the normalized chart, with integer powers. -/
noncomputable def i4ReciprocalFactors (r : α → ℝ) (a b : α) (u : List (ℤ × α)) :
    List (ℤ × ℝ) :=
  u.map fun q => (q.1, i4ReciprocalCoordinate r a b q.2)

/-- The weights of the logarithmic derivative of a factored argument. -/
def i4ReciprocalFactorWeights (u : List (ℤ × α)) : List (ℝ × α) :=
  u.map fun q => (q.1, q.2)

/-- Collect the weighted prefix operations before adding the endpoint constant. -/
def i4ReciprocalPrefixSum (v : List (ℝ × α)) (u : I4ReciprocalSum α) :
    I4ReciprocalSum α :=
  v.flatMap fun q => u.prepend q.2 q.1

omit [DecidableEq α] in
theorem i4_reciprocal_prefix_sum_nonempty (v : List (ℝ × α)) (u : I4ReciprocalSum α)
    (q : ℝ × List α) (hq : q ∈ i4ReciprocalPrefixSum v u) : q.2 ≠ [] := by
  obtain ⟨e, _, he⟩ := List.mem_flatMap.mp hq
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
  exact List.cons_ne_nil _ _

/-- Prefix-sum primitive, with the displayed initial finite part. -/
def i4ReciprocalWithInitial (c : ℝ) (v : List (ℝ × α)) (u : I4ReciprocalSum α) :
    I4ReciprocalSum α :=
  (c, []) :: i4ReciprocalPrefixSum v u

theorem i4_reciprocal_with_initial_coeff (a : α) (c : ℝ) (v : List (ℝ × α))
    (u : I4ReciprocalSum α) : ((i4ReciprocalWithInitial c v u).initialPolynomial a).coeff 0 = c :=
  i4_reciprocal_sum_initial_coeff_const_append a c _ (i4_reciprocal_prefix_sum_nonempty v u)

variable {r : α → ℝ} {a b : α}

theorem i4_reciprocal_with_initial_hasDerivAt
    (hinj : Function.Injective r) (hab : a ≠ b)
    (hno : ∀ e, i4ReciprocalCoordinate r a b e ∉ Ioo 0 1)
    (c : ℝ) (v : List (ℝ × α)) (u : I4ReciprocalSum α) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt ((i4ReciprocalWithInitial c v u).value r a b)
      ((v.map fun q => q.1 * i4ReciprocalKernel r a b q.2 x).sum * u.value r a b x) x := by
  have H := i4_reciprocal_sum_prepend_list_hasDerivAt hinj hab hno v u hx
  have hc := (hasDerivAt_const x c).add H
  refine (hc.congr_deriv (zero_add _)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => ?_)
  trans ([(c, [])] ++ i4ReciprocalPrefixSum v u : I4ReciprocalSum α).value r a b t
  · rfl
  · rw [i4_reciprocal_sum_append_value, i4_reciprocal_sum_const_value]
    rfl

omit [DecidableEq α] in
theorem i4_reciprocal_factors_ne
    (hno : ∀ e, i4ReciprocalCoordinate r a b e ∉ Ioo 0 1)
    {x : ℝ} (hx : x ∈ Ioo 0 1) (u : List (ℤ × α)) :
    ∀ q ∈ i4ReciprocalFactors r a b u, x ≠ q.2 := by
  intro q hq h
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
  change x = i4ReciprocalCoordinate r a b p.2 at h
  exact hno p.2 (h ▸ hx)

omit [DecidableEq α] in
theorem i4_reciprocal_factor_pole_sum (u : List (ℤ × α)) (x : ℝ) :
    i4OuterPoleSum (i4OuterFactorPowers (i4ReciprocalFactors r a b u)) x =
      ((i4ReciprocalFactorWeights u).map fun q => q.1 * i4ReciprocalKernel r a b q.2 x).sum := by
  simp only [i4OuterPoleSum, i4OuterFactorPowers, i4ReciprocalFactors, i4ReciprocalFactorWeights,
    List.map_map, Function.comp_def, i4ReciprocalKernel, div_eq_mul_inv]

/-- Reciprocal expansion of a factored logarithm. -/
noncomputable def i4ReciprocalLogSum (r : α → ℝ) (a b : α) (c : ℝ) (u : List (ℤ × α)) :
    I4ReciprocalSum α :=
  i4ReciprocalWithInitial (log (i4OuterLocalUnit c (i4ReciprocalFactors r a b u) 0 1 0))
    (i4ReciprocalFactorWeights u) [(1, [])]

theorem i4_reciprocal_log_sum_eq (hinj : Function.Injective r) (hab : a ≠ b)
    (hno : ∀ e, i4ReciprocalCoordinate r a b e ∉ Ioo 0 1)
    {c : ℝ} (hc : c ≠ 0) (u : List (ℤ × α)) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    log (i4OuterFactor c (i4ReciprocalFactors r a b u) x) =
      (i4ReciprocalLogSum r a b c u).value r a b x := by
  let A := i4ReciprocalFactors r a b u
  let v := i4ReciprocalFactorWeights u
  let c₀ := log (i4OuterLocalUnit c A 0 1 0)
  have hL : I4OuterLogExpansion (𝓝[>] 0) (fun u => log (i4OuterFactor c A u))
      (i4OuterLogFactorPolynomial c A 0 1) := by
    have H := i4_outer_log_expansion_factor (c := c) (e := 0) (s := 1) hc one_ne_zero A
    exact i4_outer_log_expansion_congr H
      (Eventually.of_forall fun _ => by simp only [one_mul, zero_add])
  refine i4_outer_eq_of_deriv_of_constant_coeff (f := fun t => log (i4OuterFactor c A t))
    (g := (i4ReciprocalLogSum r a b c u).value r a b) (d := fun t =>
    (v.map fun q => q.1 * i4ReciprocalKernel r a b q.2 t).sum) ?_ ?_ hL
    (i4_reciprocal_sum_expansion hinj hab hno (i4ReciprocalLogSum r a b c u)) ?_ hx
  · intro t ht
    have hne := i4_outer_factor_ne_zero hc (i4_reciprocal_factors_ne hno ht u)
    have h := (i4_hasDerivAt_outer_factor (C := c) (i4_reciprocal_factors_ne hno ht u)).log hne
    refine h.congr_deriv ?_
    rw [mul_comm (i4OuterFactor c A t), mul_div_cancel_right₀ _ hne]
    exact i4_reciprocal_factor_pole_sum u t
  · intro t ht
    have h := i4_reciprocal_with_initial_hasDerivAt hinj hab hno c₀ v [(1, [])] ht
    rwa [i4_reciprocal_sum_const_value, mul_one] at h
  · rw [i4ReciprocalLogSum, i4_reciprocal_with_initial_coeff]
    simp [i4OuterLogFactorPolynomial, coeff_add, mul_coeff_zero]
    rfl

end QED.ThreeLoopE

end
