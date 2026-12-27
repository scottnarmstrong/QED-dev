/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.ColumnEnd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The conditions at the ends in the form for the linear system

`NearCols.smul`: a multiple of a solution. `row_int`: a condition with rational coefficients `q / Δ`
for the distance `Y - V`, as a condition with integers for a multiple of this distance.
-/

@[expose] public section

open Finset

namespace QED.Quadrature.ComplexPanel

/-- A multiple of the functions, with the same multiple of the coefficients. -/
theorem NearCols.smul {B : Panel} {N : ℕ} {Cs : List Column} {Z : ℕ → ℂ → ℂ} {x : ℕ → ℝ} {z : ℂ}
    {E : List ℕ} (h : NearCols B N Cs Z x z E) (t : ℝ) :
    NearCols B N Cs (fun i T => t * Z i T) (fun c => t * x c) z E := by
  intro i hi
  have h1 := mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg t)
  have e1 : (t : ℂ) * Z i (B.ptC z) - ∑ c ∈ range Cs.length, ((t * x c : ℝ) : ℂ) *
      (B.col (Cs.getD c .zero)).fnC i z = t * (Z i (B.ptC z) - ∑ c ∈ range Cs.length,
        (x c : ℂ) * (B.col (Cs.getD c .zero)).fnC i z) := by
    rw [mul_sub, mul_sum]
    congr 1
    exact sum_congr rfl fun c _ => by push_cast; ring
  rw [e1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine h1.trans_eq ?_
  have e2 : ∑ c ∈ range Cs.length, |t * x c| * ((E.getD c 0 : ℕ) : ℝ) =
      |t| * ∑ c ∈ range Cs.length, |x c| * ((E.getD c 0 : ℕ) : ℝ) := by
    rw [mul_sum]
    exact sum_congr rfl fun c _ => by rw [abs_mul, mul_assoc]
  exact (mul_left_comm _ _ _).trans (congrArg _ e2.symm)

/-- **A condition with integers.** `h` is a condition for the distance of the real numbers `Y` from
`V`, with the coefficients `q / Δ`. It gives a condition with the coefficients `q` for the numbers
`t Y`, for a positive `t`. -/
theorem row_int {n Δ : ℕ} (hΔ : 0 < Δ) {q : ℕ → ℤ} {Y V w : ℕ → ℝ} {ζ β ε t : ℝ} (ht : 0 < t)
    (hn : 0 < n) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ M : ℝ, 0 ≤ M → (∀ i < n, |Y i - V i| ≤ w i * M) →
      |∑ i ∈ range n, (q i : ℝ) / Δ * (Y i - V i) - ζ| ≤ M * ε + β) (hw0 : 0 < w 0) (M : ℝ)
    (hM : ∀ i < n, ‖((t * Y i : ℝ) : ℂ) - ((t * V i : ℝ) : ℂ)‖ ≤ w i * M) :
    ‖∑ i ∈ range n, (((q i : ℤ) / 2 ^ 0 : ℝ) : ℂ) * (((t * Y i : ℝ) : ℂ) - ((t * V i : ℝ) : ℂ)) -
      ((t * Δ * ζ : ℝ) : ℂ)‖ ≤ Δ * ε * M + t * Δ * β := by
  have hΔR : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have h1 : ∀ i, ‖((t * Y i : ℝ) : ℂ) - ((t * V i : ℝ) : ℂ)‖ = t * |Y i - V i| := fun i => by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul,
      abs_of_pos ht]
  have hM0 : 0 ≤ M := by
    have := hM 0 hn
    rw [h1] at this
    exact nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ t * |Y 0 - V 0|).trans this) hw0
  have h2 := h (M / t) (by positivity) fun i hi => by
    have := hM i hi
    rw [h1] at this
    rw [← mul_div_assoc, le_div_iff₀ ht, mul_comm]
    exact this
  have e1 : ∑ i ∈ range n, (((q i : ℤ) / 2 ^ 0 : ℝ) : ℂ) *
      (((t * Y i : ℝ) : ℂ) - ((t * V i : ℝ) : ℂ)) - ((t * Δ * ζ : ℝ) : ℂ) =
      ((t * Δ * (∑ i ∈ range n, (q i : ℝ) / Δ * (Y i - V i) - ζ) : ℝ) : ℂ) := by
    rw [mul_sub, mul_sum]
    push_cast
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have : (Δ : ℂ) ≠ 0 := by exact_mod_cast hΔ.ne'
    field_simp
  rw [e1, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
  field_simp

end QED.Quadrature.ComplexPanel
end
