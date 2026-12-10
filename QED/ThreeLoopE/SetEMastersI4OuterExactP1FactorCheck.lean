/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactP1Chunks
public import QED.ThreeLoopE.SetEMastersI4OuterExactFactorMonomials

/-!
# Set (e), master I₄: checking endpoint groups with factored coefficients

A common polynomial denominator clears the two scalar expansions.
The checker retains the coefficient factors until that step and
sorts the scalar letters only when collecting monomials.
-/

@[expose] public section

namespace QED.ThreeLoopE

/-- Compare scalar expressions with denominator clearing on factored coefficients. -/
def i4ExactP1FactorEqual (A B : I4ExactFiniteValue) : Bool :=
  (((i4ExactFiniteFactorMonomials i4ExactP1FastResolve (.sub A B)).bind fun u =>
    i4ExactFactorPolynomialCollect i4ExactP1Common (i4ExactSortFactorMonomials u)).map
    i4ExactPolynomialSumZero).getD false

theorem i4_exact_p1_factor_equal_sound {y : ℝ} (hy : 0 < y)
    {A B : I4ExactFiniteValue} (h : i4ExactP1FactorEqual A B = true) :
    A.value y = B.value y := by
  unfold i4ExactP1FactorEqual at h
  have ho := (Option.getD_eq_iff.mp h).resolve_right (by simp)
  obtain ⟨V, hV, hZ⟩ := Option.map_eq_some_iff.mp ho
  obtain ⟨U, hU, hC⟩ := Option.bind_eq_some_iff.mp hV
  have H := i4_exact_factor_polynomial_collect_sound hy (i4ExactP1Factor y) hC
  rw [i4_exact_sorted_factor_monomials_value,
    ← i4_exact_finite_factor_monomials_sound (i4_exact_p1_fast_resolve_sound hy) hU,
    i4_exact_polynomial_sum_zero_sound y (i4ExactP1Factor y) hZ] at H
  exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (i4_exact_p1_common_ne hy))

/-- Check the finite parts of consecutive weighted atoms against a scalar expression. -/
def i4ExactP1CheckFactorGroup (e s : I4ExactRational) (u : List I4ExactP1Term)
    (F : I4ExactFiniteValue) : Bool :=
  match i4ExactSum (i4ExactP1TermValue e s) u with
  | some A => i4ExactP1FactorEqual A F
  | none => false

theorem i4_exact_p1_factor_group_sound {y : ℝ} (hy : 0 < y) {e s : I4ExactRational}
    (hs : s.value y = 1 ∨ s.value y = -1) {u : List I4ExactP1Term}
    {F : I4ExactFiniteValue} (h : i4ExactP1CheckFactorGroup e s u F = true) :
    (u.map fun q => q.1.value y *
      i4OuterAtomFinite q.2.1 q.2.2 (y / (1 + 2 * y)) (e.value y) (s.value y)).sum = F.value y := by
  unfold i4ExactP1CheckFactorGroup at h
  split at h
  next A hA =>
    refine (i4_exact_sum_sound ?_ hA).trans (i4_exact_p1_factor_equal_sound hy h)
    intro q B hB
    obtain ⟨C, hC, hBC⟩ := Option.map_eq_some_iff.mp hB
    rw [← hBC]
    simp only [I4ExactFiniteValue.value, i4_exact_atom_value_sound hy hs hC]
  next => contradiction

end QED.ThreeLoopE

end
