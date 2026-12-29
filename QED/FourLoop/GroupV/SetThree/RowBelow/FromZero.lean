/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Rows.MatrixEntries
public import QED.FourLoop.GroupV.SetThree.PathBoundTrees
public import QED.FourLoop.GroupV.SetThree.PathEnds
public import QED.FourLoop.GroupV.SetThree.RowBelow.AtZero
public import QED.FourLoop.GroupV.SetThree.RowBelow.Bounds
public import QED.FourLoop.GroupV.SetThree.RowBelow.Derivatives
public import QED.FourLoop.GroupV.SetThree.RowBelow.Row
public import QED.FourLoop.GroupV.SetThree.RowChange

/-!
# The row for `0 < t < 1` from `t = 0` to `t = 1`

`tests` collects all data and all tests of the row: its legs and joints, the change from the
functions of the path, the bounds, the sum of the errors, and the conditions at `t = 0`. There is no
hypothesis about the numbers left. The bounds of the functions of the path have the form of
`boundedOnLeg_before_one`.

A function of the path has a value at `t = 0`, or it is bounded by a logarithm times `1 / t`. In
the second case its bound in `pathBounds` has the power `1`. The tests read this power instead of
the function itself, which would take more time.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.RowBelow

open Finset Polynomial QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows

noncomputable section

/-! ### The bounds and the errors -/

/-- The numbers without the powers of `t`. -/
theorem pathBoundsZero_get (i : Fin 358) : pathBoundsZero.get i = (fnBnd (pathFunction i), 0) := by
  rw [pathBoundsZero, ITree.get_map, pathBounds_below]

/-- The bound of the function `j` on the leg `k`, from the list of the numbers. -/
theorem b_row (k j : ℕ) : row.b k j =
    ((functionBounds.getD k []).getD j 0 : ℚ) / ((2 ^ boundExponent : ℕ) : ℚ) := by
  rw [Stored.b, Nat.cast_pow]
  rfl

/-- The combinations of the functions of the path without the factors `t`. -/
def reducedMatrix : Matrix (Fin size) (Fin 358) ℚ[X] :=
  storedMatrix size 358 (dropFactor pathBounds functionMatrix)

/-- The matrix of the row is `reducedMatrix` with a factor `t` in some columns. -/
theorem functions_S (j : Fin size) (i : Fin 358) :
    functions.S j i = X ^ edgePow (pathFunction i) * reducedMatrix j i := by
  have h := storedMatrix_eq_mul_dropFactor (n := 358) dropFactorTest_pathBounds j i
  rwa [pathBounds_below] at h

/-- The bounds of the functions of the row on a leg, from the test `legBoundTest`. -/
theorem sum_taylorBound_le_of_test {k u v : ℕ} (hv : 0 < v)
    (h : legBoundTest pathBoundsZero u v (2 ^ boundExponent) (dropFactor pathBounds functionMatrix)
      (functionBounds.getD k []) = true)
    (h₀ : 0 ≤ row.x k) (h₁ : row.x k ≤ (u : ℚ) / v) (h₂ : row.x (k + 1) = (u : ℚ) / v)
    (j : Fin size) :
    ∑ i, taylorBound (reducedMatrix j i) (row.x k) (row.x (k + 1)) *
      (fnBnd (pathFunction i) : ℚ) ≤ row.b k j := by
  have h3 := legBoundTest_sound (n := 358) h hv (by decide) h₀ h₁ j
  rw [b_row, h₂]
  refine le_of_eq_of_le (sum_congr rfl fun i _ => ?_) h3
  rw [ITree.boundAt, pathBoundsZero_get, pow_zero, mul_one]
  rfl

/-- **The bounds of the functions of the row** on the legs. -/
theorem sum_taylorBound_le : ∀ k ≤ 4, ∀ j : Fin size,
    ∑ i, taylorBound (reducedMatrix j i) (row.x k) (row.x (k + 1)) *
      (fnBnd (pathFunction i) : ℚ) ≤ row.b k j := by
  intro k hk
  interval_cases k
  · exact sum_taylorBound_le_of_test (by norm_num) legBounds0 (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact sum_taylorBound_le_of_test (by norm_num) legBounds1 (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact sum_taylorBound_le_of_test (by norm_num) legBounds2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact sum_taylorBound_le_of_test (by norm_num) legBounds3 (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact sum_taylorBound_le_of_test (by norm_num) legBounds4 (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- **The sum of the errors of the row** up to `t = 1`. -/
theorem errorUpTo_row_le : errorUpTo (row.row size) 4 ≤ (errorBound : ℝ) := by
  have h : errorUpToRat row size 4 ≤ errorBound :=
    le_of_eq_of_le (SameNum.errorUpToRat ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ size 4)
      errorUpToRat_le_errorBound
  refine le_of_eq_of_le (errorUpTo_eq row size 4) ?_
  exact_mod_cast h

/-! ### The functions at zero -/

/-- The function `i` of the path has a value at `t = 0` if its bound has no power of `t`. -/
theorem fnConv_pathFunction (i : Fin 358) :
    fnConv (pathFunction i) = Nat.beq (pathBounds.get i).2 0 := by
  rw [pathBounds_below, edgePow]
  cases fnConv (pathFunction i) <;> rfl

/-- The powers of `t` in the functions of the row at `t = 0`, and which of these functions have a
value there. -/
theorem rates_test : ((List.range size).all fun j => decide (functionExponents.get j ≤ 16) &&
    (functionMatrix.getD j []).all fun e => bif Nat.beq (pathBounds.get e.1).2 0 then
      decide (functionExponents.get j ≤ 4) && (decide (e.2.2.getD 0 0 = 0) || limits.get j)
      else decide (functionExponents.get j ≤ 15) &&
        (decide (e.2.2.getD 0 0 = 0) || !limits.get j)) = true := by
  decide +kernel

/-- The power of the function `j` of the row is at most `1`. -/
theorem functionExponents_le (j : Fin size) : functionExponents.get j ≤ 16 :=
  of_decide_eq_true
    ((Bool.and_eq_true _ _).mp (List.all_eq_true.1 rates_test j (List.mem_range.2 j.2))).1

/-- The powers of the functions of the path in the function `j` of the row. -/
theorem rate_le (j : Fin size) (i : Fin 358) (h : functions.S j i ≠ 0) :
    functionExponents.get j ≤ sizesAtZero.p i + 16 * edgePow (pathFunction i) := by
  obtain ⟨e, he, h1⟩ := exists_mem_of_storedMatrix_ne_zero h
  have h2 := List.all_eq_true.1
    ((Bool.and_eq_true _ _).mp (List.all_eq_true.1 rates_test j (List.mem_range.2 j.2))).2 e he
  rw [h1, ← fnConv_pathFunction] at h2
  change _ ≤ zeroExponent i + _
  rw [zeroExponent, edgePow]
  cases h3 : fnConv (pathFunction i) <;> rw [h3] at h2 <;>
    exact of_decide_eq_true ((Bool.and_eq_true _ _).mp h2).1

/-- The functions of the path in the function `j` of the row that are not multiplied by `t` have a
value at `t = 0` if the function `j` has one. -/
theorem limits_eq (j : Fin size) (i : Fin 358) (h : (functions.S j i).coeff 0 ≠ 0) :
    sizesAtZero.c i = limits.get j := by
  obtain ⟨e, he, h1, h2⟩ := exists_mem_of_constEntry_ne_zero
    ((coeff_zero_storedMatrix j i).symm.trans_ne h)
  have h3 := List.all_eq_true.1
    ((Bool.and_eq_true _ _).mp (List.all_eq_true.1 rates_test j (List.mem_range.2 j.2))).2 e he
  rw [h1, ← fnConv_pathFunction, decide_eq_false h2, Bool.false_or, Bool.false_or] at h3
  change fnConv (pathFunction i) = _
  cases h4 : fnConv (pathFunction i) <;> rw [h4] at h3 <;>
    have h5 := ((Bool.and_eq_true _ _).mp h3).2
  · exact ((Bool.not_eq_true' _).mp h5).symm
  · exact h5.symm

/-- The further rows that the row uses are among those with a certificate. -/
theorem lt_of_lt_length_used {a : ℕ} (ha : a < further.used.length) : a < derivativeRows.n :=
  (ha.trans_eq length_used).trans_le (by decide +kernel)

/-- The function of the path and the number of the derivatives in the further row `a`. -/
def furtherIndex (a : Fin further.used.length) : Fin 358 × ℕ :=
  (⟨derivativeRows.index a, DerivativeRows.index_lt numbers_test (lt_of_lt_length_used a.2)⟩,
    derivativeRows.order a)

/-- The orders of the derivatives and their powers at `t = 0`. -/
theorem furtherExponents_test : ((List.range 217).all fun a =>
    Nat.ble (derivativeRows.order a) 5 && decide (furtherExponents.get a ≤
      bif Nat.beq (pathBounds.get (derivativeRows.index a)).2 0 then
        (bif Nat.beq (derivativeRows.order a) 0 then 0 else 4) else -1)) = true := by
  decide +kernel

/-- The power of a derivative of a function of the path, from `pathBounds`. -/
theorem pow_sizesAtZero (i : Fin 358) (k : ℕ) : sizesAtZero.pow i k =
    bif Nat.beq (pathBounds.get i).2 0 then (bif Nat.beq k 0 then 0 else 4) else -1 := by
  rw [← fnConv_pathFunction]
  change (if k = 0 then if fnConv (pathFunction i) = true then 0 else zeroExponent i
    else zeroExponent i) = _
  rw [zeroExponent]
  cases fnConv (pathFunction i) <;> cases k <;> rfl

/-- The order and the power of the further row `a`. -/
theorem furtherExponents_le (a : Fin further.used.length) : (furtherIndex a).2 ≤ 5 ∧
    furtherExponents.get a ≤ sizesAtZero.pow (furtherIndex a).1 (furtherIndex a).2 := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.1 furtherExponents_test a
    (List.mem_range.2 (a.2.trans_eq length_used)))
  refine ⟨Nat.le_of_ble_eq_true h1, ?_⟩
  rw [pow_sizesAtZero]
  exact of_decide_eq_true h2

/-! ### The row -/

/-- **All data and all tests of the row for `0 < t < 1`.** -/
def tests : RowFromZeroTests pathValue functions (fun i t => (pathLead i).aeval t)
    (fun i j t => (pathCoefficient i j).aeval t) exceptionalPoints sizesAtZero
    (fun i => edgePow (pathFunction i)) (fun _ i => fnBnd (pathFunction i)) where
  l := 4
  ε := errorBound
  change := RowBelow.isChange rfl row_sys rfl
  legs := checkedUpTo
  err := errorUpTo_row_le
  last := by
    change ((row.x 5 : ℚ) : ℝ) = 1
    rw [show row.x 5 = 1 by decide +kernel, Rat.cast_one]
  S' := reducedMatrix
  hS := functions_S
  hB := sum_taylorBound_le
  Es := [atZero0, atZero1]
  R := 3
  Q := 16
  M := 0
  d := 42
  P := functionExponents.get
  con := limits.get
  hP := rate_le
  hP' := functionExponents_le
  hcon := limits_eq
  Xs := further.used
  ix := furtherIndex
  order a := (furtherExponents_le a).1
  cert a := (getElem_used a a.2).symm ▸ certificate rfl row_sys rfl a (lt_of_lt_length_used a.2)
  T := furtherExponents.get
  hT a := (furtherExponents_le a).2
  len := rfl
  pt := rfl
  hR := by norm_num
  hQ := by norm_num
  fin := row_sys.symm ▸ finCon_atZero

end

end QED.FourLoop.GroupV.SetThree.RowBelow
