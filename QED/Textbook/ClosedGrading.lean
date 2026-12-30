/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Complex.Basic

/-!
# Induction over the graded field and vertex coefficients
-/

@[expose] public section

namespace QED.Textbook

/-- Suppose at each order through e^(2(n+1)) the ordinary insertion sum A(m),
plus the lower insertion sums multiplied by the graded field coefficients,
vanishes. Then every ordinary insertion sum through that order vanishes.
The coefficient of the current order is one. -/
theorem closed_ordinary_zero {A z₂ : ℕ → ℂ} {n : ℕ}
    (h : ∀ m ≤ n, A m + ∑ j ∈ Finset.range m, z₂ j * A (m-j-1) = 0) :
    ∀ m ≤ n, A m = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    have hs : (∑ j ∈ Finset.range m, z₂ j * A (m-j-1)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [ih (m-j-1) (by omega) (by omega), mul_zero]
    simpa only [hs, add_zero] using h m hm

/-- If the sum of ordinary insertions and the lower insertions with field
counterterm coefficients vanishes at every order through e^(2(n+1)), then
replacing the field coefficients by arbitrary vertex coefficients also gives
zero at order e^(2(n+1)). The sequences use level j for the factor of degree
2(j+1) and m for a polarization of degree 2(m+1). -/
theorem closed_graded_zero {A z₁ z₂ : ℕ → ℂ} {n : ℕ}
    (h : ∀ m ≤ n, A m + ∑ j ∈ Finset.range m, z₂ j * A (m-j-1) = 0) :
    A n + ∑ j ∈ Finset.range n, z₁ j * A (n-j-1) = 0 := by
  have hA := closed_ordinary_zero h
  have hs : (∑ j ∈ Finset.range n, z₁ j * A (n-j-1)) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [hA _ (by omega), mul_zero]
  rw [hA n le_rfl, hs, add_zero]

end QED.Textbook

end
