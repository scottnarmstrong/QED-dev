/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Polynomials given by lists of integers

The entry of index `k` is the coefficient of `x ^ k`. A row of polynomials acts on a list of
numbers.
-/

@[expose] public section
namespace QED.Quadrature.ListPoly

noncomputable section

/-- The value of a polynomial. -/
def ev (l : List ℤ) (x : ℝ) : ℝ := l.foldr (fun c s => c + x * s) 0

theorem ev_nil (x : ℝ) : ev [] x = 0 := rfl
theorem ev_cons (c : ℤ) (l : List ℤ) (x : ℝ) : ev (c :: l) x = c + x * ev l x := rfl

/-- The value of a row of polynomials on a list of numbers. -/
def dot : List (List ℤ) → List ℝ → ℝ → ℝ
  | n :: N, y :: Y, x => ev n x * y + dot N Y x
  | _, _, _ => 0

theorem dot_eq_sum (x : ℝ) : ∀ (n : ℕ) (N : List (List ℤ)) (Y : List ℝ), Y.length = n →
    dot N Y x = ∑ j : Fin n, ev (N.getD j []) x * Y.getD j 0
  | _, [], Y, _ => by cases Y <;> simp [dot, ev_nil]
  | 0, _ :: _, [], _ => by simp [dot]
  | n + 1, c :: N, y :: Y, h => by
    rw [dot, Fin.sum_univ_succ, dot_eq_sum x n N Y (by simpa using h)]
    simp

end

end QED.Quadrature.ListPoly
end
