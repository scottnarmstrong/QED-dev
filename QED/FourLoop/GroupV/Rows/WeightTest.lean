/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Rows.JointColumns

/-!
# The weights of the values at `t = 0`

The first row of a value has a limit at `t = 1` that is close to a sum of the values at `t = 0`
with weights (`RowFromZero.weight`): a row vector times the constant terms of the matrix `S` of the
change of the functions. `columnWeight` is the weight of one function as a sum over the entries of
its column of `S`, `weightTest` compares all weights with the numbers that they should be, and
`abs_weight_sub_le` says what the test proves.
-/

open Finset Polynomial
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

@[expose] public section

namespace QED.FourLoop.GroupV.Rows

noncomputable section

/-- The sum over the entries of a column of the matrix: the numbers `x j` with the mark `con j`,
times the constant terms. -/
def columnWeight (con : ℕ → Bool) (x : ℕ → ℤ) (c : List (ℕ × ℕ × List ℤ)) : ℚ :=
  List.rec 0 (fun e _ s => bif con e.1 then (Int.mul (x e.1) (e.2.2.getD 0 0) : ℤ) / e.2.1 + s
    else s) c

/-- What `columnWeight` computes. -/
theorem columnWeight_eq (con : ℕ → Bool) (x : ℕ → ℤ) (c : List (ℕ × ℕ × List ℤ)) :
    columnWeight con x c = (c.map fun e =>
      (if con e.1 then (x e.1 : ℚ) else 0) * ((e.2.2.getD 0 0 : ℚ) / e.2.1)).sum := by
  induction c with
  | nil => rfl
  | cons e c ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    change (bif con e.1 then ((x e.1 * e.2.2.getD 0 0 : ℤ) : ℚ) / e.2.1 + columnWeight con x c
      else columnWeight con x c) = _
    cases con e.1 with
    | true => simp [mul_div_assoc]
    | false => simp

/-- The test: for all functions from the number `i` on, the weight times `d` is close to `d` times
the number `g i`. The allowed difference is `d * η i`, which is needed only if there is a
difference. -/
def weightTest (con : ℕ → Bool) (x : ℕ → ℤ) (d : ℕ) (g η : ℕ → ℚ) (c : MatrixRows) : ℕ → Bool :=
  List.rec (fun _ => true) (fun a _ ih i =>
    and (or (decide (columnWeight con x a = d * g i))
      (decide (|columnWeight con x a - d * g i| ≤ d * η i))) (ih (Nat.succ i))) c

/-- What the test says for one function. -/
private theorem weightTest_sound {con : ℕ → Bool} {x : ℕ → ℤ} {d : ℕ} {g η : ℕ → ℚ}
    (hη : ∀ i, 0 ≤ η i) : ∀ {c : MatrixRows} {k : ℕ}, weightTest con x d g η c k = true →
      ∀ i < c.length,
      |columnWeight con x (c.getD i []) - d * g (k + i)| ≤ d * η (k + i) := by
  intro c
  induction c with
  | nil => intro _ _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | cons a c ih =>
    intro k h i hi
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
    cases i with
    | zero =>
      rcases (Bool.or_eq_true _ _).to_iff.1 h1 with h1 | h1
      · rw [show columnWeight con x ((a :: c).getD 0 []) = d * g (k + 0) from
          of_decide_eq_true h1, sub_self, abs_zero]
        exact mul_nonneg (Nat.cast_nonneg d) (hη _)
      · exact of_decide_eq_true h1
    | succ i =>
      rw [show k + (i + 1) = Nat.succ k + i by omega]
      exact ih h2 i (Nat.lt_of_succ_lt_succ hi)

/-- The constant term of an entry of the matrix. -/
private theorem coeff_zero_entryPolynomial (g : ℕ × List ℤ) :
    (entryPolynomial g).coeff 0 = (g.2.getD 0 0 : ℚ) / g.1 := by
  rw [entryPolynomial, coeff_C_mul, coeff_map, coeff_polL, div_eq_mul_inv, mul_comm]
  rfl

/-- **The weights are close to the numbers `g i`**, for a row vector `f` that is `x / d` at the
functions with the mark `con`. The tests of the entries say that `c` contains the columns of the
matrix `l`. -/
theorem abs_weight_sub_le {l c : MatrixRows} {gl gc : ℕ → List (ℕ × ℕ × List ℤ)} {N n : ℕ}
    (hl : (List.range N).map gl = l) (hc : (List.range n).map gc = c)
    (h₁ : entriesTest gc n l 0 = true) (h₂ : entriesTest gl N c 0 = true)
    {con : ℕ → Bool} {x : ℕ → ℤ} {d : ℕ} {g η : ℕ → ℚ} (hd : 0 < d)
    (hη : ∀ i, 0 ≤ η i) (h : weightTest con x d g η c 0 = true)
    {f : ℕ → ℚ} (hf : ∀ j < N, con j = true → f j = x j / d) (i : Fin n) :
    |(∑ j : Fin N, if con j then f j * (storedMatrix N n l j i).coeff 0 else 0) - g i| ≤ η i := by
  have h0 : (0 : ℚ) < d := by exact_mod_cast hd
  have h1 : (∑ j : Fin N, if con j then f j * (storedMatrix N n l j i).coeff 0 else 0) =
      columnWeight con x (c.getD i []) / d := by
    have h2 := congrArg (Polynomial.coeff · 0) (sum_rows_eq_sum_column hl hc h₁ h₂
      (fun j => C ((if con j then (x j : ℚ) else 0) / d)) i.2)
    have h3 : ((c.getD i []).map fun e => C ((if con e.1 then (x e.1 : ℚ) else 0) / d) *
        entryPolynomial e.2).sum.coeff 0 = columnWeight con x (c.getD i []) / d := by
      rw [columnWeight_eq, coeff_zero_eq_eval_zero, ← coe_evalRingHom, map_list_sum, List.map_map,
        div_eq_mul_inv, ← List.sum_map_mul_right]
      refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
      rw [Function.comp_apply, coe_evalRingHom, ← coeff_zero_eq_eval_zero, coeff_C_mul,
        coeff_zero_entryPolynomial]
      ring
    refine Eq.trans ?_ (h2.trans h3)
    rw [finsetSum_coeff, ← Fin.sum_univ_eq_sum_range (fun j =>
      (C ((if con j then (x j : ℚ) else 0) / d) * matrixEntry (l.getD j []) i).coeff 0) N]
    refine sum_congr rfl fun j _ => ?_
    rw [coeff_C_mul]
    change _ = _ * (storedMatrix N n l j i).coeff 0
    split_ifs with h4
    · rw [hf j j.2 h4]
    · rw [zero_div, zero_mul]
  have h2 : (i : ℕ) < c.length := by
    rw [← hc, List.length_map, List.length_range]
    exact i.2
  have h3 := weightTest_sound hη h i h2
  rw [zero_add] at h3
  rw [h1, div_sub' h0.ne', abs_div, abs_of_pos h0, div_le_iff₀ h0, mul_comm (η _)]
  exact h3

end

end QED.FourLoop.GroupV.Rows
